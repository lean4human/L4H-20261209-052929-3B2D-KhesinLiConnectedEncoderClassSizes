import Mathlib.Combinatorics.SimpleGraph.Bipartite

/- Definitions adapted from TrureTuring's KhesinLiEquivalenceClasses
   (Apache-2.0, revision 837f9c718ae0607cf45876459311ba4677717d22). -/

/-- Add input row `j` to input row `i` modulo two. -/
def khesinLiAddInputRow {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n))
    (i j : Fin k) : SimpleGraph (Fin k ⊕ Fin n) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | Sum.inl a, Sum.inr o =>
        if a = i then Xor (G.Adj (Sum.inl i) (Sum.inr o))
          (G.Adj (Sum.inl j) (Sum.inr o)) else G.Adj x y
    | Sum.inr o, Sum.inl a =>
        if a = i then Xor (G.Adj (Sum.inl i) (Sum.inr o))
          (G.Adj (Sum.inl j) (Sum.inr o)) else G.Adj x y
    | _, _ => G.Adj x y

/-- The five decoration-free encoder moves from Conjecture 6.3. -/
inductive khesinLiEncoderStep {k n : ℕ} :
    SimpleGraph (Fin k ⊕ Fin n) → SimpleGraph (Fin k ⊕ Fin n) → Prop
  | complement (G : SimpleGraph (Fin k ⊕ Fin n)) (v : Fin k ⊕ Fin n) :
      khesinLiEncoderStep G
        (SimpleGraph.fromRel fun x y => Xor (G.Adj x y) (G.Adj v x ∧ G.Adj v y))
  | permuteOutputs (G : SimpleGraph (Fin k ⊕ Fin n)) (σ : Equiv.Perm (Fin n)) :
      khesinLiEncoderStep G
        (G.map (Equiv.sumCongr (Equiv.refl (Fin k)) σ).toEmbedding)
  | permuteInputs (G : SimpleGraph (Fin k ⊕ Fin n)) (τ : Equiv.Perm (Fin k)) :
      khesinLiEncoderStep G
        (G.map (Equiv.sumCongr τ (Equiv.refl (Fin n))).toEmbedding)
  | rowOperation (G : SimpleGraph (Fin k ⊕ Fin n)) (i j : Fin k) (h : i ≠ j) :
      khesinLiEncoderStep G (khesinLiAddInputRow G i j)
  | removeInputEdge (G : SimpleGraph (Fin k ⊕ Fin n)) (i j : Fin k) :
      khesinLiEncoderStep G (G.deleteEdges {s(Sum.inl i, Sum.inl j)})

/-- The operations used to renormalize an encoder after one encoder move. -/
inductive khesinLiRenormStep {k n : ℕ} :
    SimpleGraph (Fin k ⊕ Fin n) → SimpleGraph (Fin k ⊕ Fin n) → Prop
  | permuteOutputs (G : SimpleGraph (Fin k ⊕ Fin n)) (σ : Equiv.Perm (Fin n)) :
      khesinLiRenormStep G
        (G.map (Equiv.sumCongr (Equiv.refl (Fin k)) σ).toEmbedding)
  | permuteInputs (G : SimpleGraph (Fin k ⊕ Fin n)) (τ : Equiv.Perm (Fin k)) :
      khesinLiRenormStep G
        (G.map (Equiv.sumCongr τ (Equiv.refl (Fin n))).toEmbedding)
  | rowOperation (G : SimpleGraph (Fin k ⊕ Fin n)) (i j : Fin k) (h : i ≠ j) :
      khesinLiRenormStep G (khesinLiAddInputRow G i j)
  | removeInputEdge (G : SimpleGraph (Fin k ⊕ Fin n)) (i j : Fin k) :
      khesinLiRenormStep G (G.deleteEdges {s(Sum.inl i, Sum.inl j)})

/-- Normalized encoders have no input-input or pivot-pivot edges and an identity pivot block. -/
def khesinLiNormalized {k n : ℕ} (G : SimpleGraph (Fin k ⊕ Fin n)) : Prop :=
  (∀ i j : Fin k, ¬ G.Adj (Sum.inl i) (Sum.inl j)) ∧
  (∀ (i : Fin k) (j : Fin n), j.val < k →
    (G.Adj (Sum.inl i) (Sum.inr j) ↔ j.val = i.val)) ∧
  (∀ j j' : Fin n, j.val < k → j'.val < k →
    ¬ G.Adj (Sum.inr j) (Sum.inr j'))

/-- One encoder move followed by a possibly empty renormalization sequence. -/
def khesinLiNormalizedStep {k n : ℕ}
    (G H : SimpleGraph (Fin k ⊕ Fin n)) : Prop :=
  khesinLiNormalized G ∧ khesinLiNormalized H ∧
    ∃ Z, khesinLiEncoderStep G Z ∧
      Relation.ReflTransGen khesinLiRenormStep Z H

/-- The cardinality of a normalized labelled encoder equivalence class. -/
noncomputable def khesinLiClassSize {k n : ℕ}
    (G : SimpleGraph (Fin k ⊕ Fin n)) : ℕ :=
  Nat.card {H : SimpleGraph (Fin k ⊕ Fin n) //
    khesinLiNormalized H ∧ Relation.EqvGen khesinLiNormalizedStep G H}

/-- Khesin and Li's Conjecture 7.1 in the normalized labelled graph model. -/
def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, 0 < k → k < n →
    ∀ G : SimpleGraph (Fin k ⊕ Fin n), khesinLiNormalized G →
      (∀ H : SimpleGraph (Fin k ⊕ Fin n), khesinLiNormalized H →
        Relation.EqvGen khesinLiNormalizedStep G H → H.Connected) →
      3 ^ k ∣ khesinLiClassSize G
