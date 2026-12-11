-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConjecture52

private theorem discreteParkingRemaining_eq {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (available : Finset V) (v : V) :
    discreteParkingRemaining G available v = Parking.after G available v := rfl

private theorem discreteParkingSequentialCdf_eq {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) (available : Finset V) :
    discreteParkingSequentialCdf G k available = Parking.seq G k available := by
  induction k generalizing available with
  | zero => rfl
  | succ k ih =>
      simp only [discreteParkingSequentialCdf, Parking.seq, ih, discreteParkingRemaining_eq]

private theorem discreteParkingStaticCdf_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) :
    discreteParkingStaticCdf G k = Parking.static G k := by
  unfold discreteParkingStaticCdf Parking.static
  refine congrArg (fun jammed : Finset (Finset V) =>
    ((jammed.filter (fun s => s.card ≤ k)).card : ℚ) / (jammed.card : ℚ)) ?_
  apply Finset.ext
  intro s
  simp only [discreteParkingJammedSets, Finset.mem_filter, Parking.jammed]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro universalDominance
  apply Parking.not_conjecture52
  intro V _ _ G _ _ k
  simpa only [discreteParkingSequentialCdf_eq, discreteParkingStaticCdf_eq] using
    universalDominance V G k
