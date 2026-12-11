import Mathlib

def discreteParkingRemaining {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (available : Finset V) (v : V) : Finset V :=
  available.filter (fun w => !(decide (v = w) || decide (G.Adj v w)))

def discreteParkingSequentialCdf {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Nat → Finset V → ℚ
  | 0, available => if available = ∅ then 1 else 0
  | k + 1, available =>
      if available = ∅ then 1
      else
        (∑ v ∈ available, discreteParkingSequentialCdf G k
          (discreteParkingRemaining G available v)) / (available.card : ℚ)

noncomputable def discreteParkingJammedSets {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter
    (fun s => Maximal G.IsIndepSet (s : Set V))

noncomputable def discreteParkingStaticCdf {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : Nat) : ℚ :=
  let jammed := discreteParkingJammedSets G
  ((jammed.filter (fun s => s.card ≤ k)).card : ℚ) / (jammed.card : ℚ)

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ k : Nat, discreteParkingSequentialCdf G k Finset.univ ≤ discreteParkingStaticCdf G k
