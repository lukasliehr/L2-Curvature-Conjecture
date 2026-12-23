import Curvature.Connection.Equations.BoxLaplacian
import Curvature.Recovery.Datum.Quantities
import Curvature.Recovery.Order.LeafArrays

/-!
# Generating identities for the forcing of the potential

Lemma `st:all-forcing:identities`. In any smooth maximal foliation with an adapted frame, the wave
operator of a solution of `-ΔB = curl A` satisfies `ΔG = -□ curl A - [□,Δ]B` with `G = □B`. The
wave operator of a derivative along a word is the derivative of `G` plus one commutator for each
letter of the word. The commutator of the wave operator with the leaf Laplacian is expressed by
`[T,Δ]` and `[a·∇,Δ]` through the splitting `□ = -T² + Δ + a·∇`. No vacuum or Coulomb condition
is used.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (FrameAlgebra Mat Setting ev operatorComm)
open LapseWords (dW)

namespace Generating

/-! ### Identities in a frame algebra -/

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

theorem box_neg_algebra (f : B) : E.box (-f) = -E.box f := by
  simp only [E.box_split,map_neg,E.laplacian_neg,mul_neg,Finset.sum_neg_distrib]
  ring

/-- The commutator of the wave operator with the leaf Laplacian in a frame algebra. -/
theorem box_lap_algebra (f : B) : E.box (E.lap f) - E.lap (E.box f) =
    -E.T (E.T (E.lap f) - E.lap (E.T f)) - (E.T (E.lap (E.T f)) - E.lap (E.T (E.T f))) +
      (∑ i, E.a i * E.d i (E.lap f) - E.lap (∑ i, E.a i * E.d i f)) := by
  rw [E.box_split,E.box_split f,E.laplacian_add,E.laplacian_add,E.laplacian_neg,map_sub]
  ring

end Algebra

/-! ### The identities on the foliation -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*} {f : M → ℝ}

theorem box_neg (hf : SmoothScalar I f) (p : M) : C.box (fun q => -f q) p = -C.box f p := by
  have h := congrArg (ev I p) (box_neg_algebra C.algebra ⟨f,hf⟩)
  rw [map_neg,C.ev_box,C.ev_box] at h
  exact h

/-- **Lemma** `st:all-forcing:identities` (c), `[□,Δ]f = -T[T,Δ]f - [T,Δ]Tf + [a·∇,Δ]f`. -/
theorem wave_laplacian (hf : SmoothScalar I f) (p : M) : operatorComm C.box C.lap f p =
    -C.T (operatorComm C.T C.lap f) p - operatorComm C.T C.lap (C.T f) p +
      operatorComm C.dotA C.lap f p := by
  let F : Connection.smoothAlgebra I M := ⟨f,hf⟩
  let A := C.algebra
  have hl (G : Connection.smoothAlgebra I M) : (A.lap G).1 = C.lap G.1 :=
    funext fun q => C.ev_lap q G
  have hb (G : Connection.smoothAlgebra I M) : (A.box G).1 = C.box G.1 :=
    funext fun q => C.ev_box q G
  have ha (G : Connection.smoothAlgebra I M) : (∑ i, A.a i * A.d i G).1 = C.dotA G.1 :=
    funext fun q => by
      change ev I q (∑ i, A.a i * A.d i G) = _
      simp only [map_sum,map_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (C.ev_a q i) (C.ev_d q i G)
  have hc : (A.T (A.lap F) - A.lap (A.T F)).1 = operatorComm C.T C.lap f := funext fun q => by
    change ev I q (A.T (A.lap F) - A.lap (A.T F)) = _
    rw [map_sub,C.ev_T,C.ev_lap,hl]
    rfl
  have h := congrArg (ev I p) (box_lap_algebra A F)
  simp only [map_sub,map_add,map_neg] at h
  rw [C.ev_box,C.ev_lap,hl,hb] at h
  refine h.trans (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg Neg.neg ?_) ?_) ?_)
  · rw [← map_sub (ev I p),← map_sub A.T,C.ev_T,hc]
  · rw [C.ev_T,C.ev_lap,hl]
    rfl
  · rw [C.ev_lap,ha]
    refine congrArg₂ (· - ·) ((congrFun (ha (A.lap F)) p).trans ?_) rfl
    rw [hl]

variable {U : M → κ → ℝ} (hU : SmoothArray I U)
include hU

/-- **Lemma** `st:all-forcing:identities` (b), `F_W = d_W G + ∑ d_{W₁}[□,d_i]d_{W₂}U` for a smooth
array `U` with `G = □U` and `F_W = □(d_W U)`. The `k`-th summand marks the `k`-th letter of the
word, `W = W₁ i W₂`. -/
theorem wave_word (W : List (Fin 3)) (p : M) (b : κ) : waveWord C U W p b =
    dW C W (fun q => waveField C U q b) p + ∑ k : Fin W.length, dW C (W.take k)
      (operatorComm C.box (fun f q => C.d f q W[k]) (dW C (W.drop (k + 1)) fun q => U q b)) p := by
  have h := Connection.Words.ordered_commutator (e := fun i : Fin 3 => C.e i.succ)
    (fun i => C.smooth i.succ) (U := C.box) (fun _ => box_smooth C) W (hU b) p
  exact sub_eq_iff_eq_add'.mp h

omit hU

/-- **Lemma** `st:all-forcing:identities` (a), `ΔG = -□ curl A - [□,Δ]B` with `G = □B` for a
triple `B` of matrices with `-ΔB = curl A`. Only the smoothness of `curl A` is used. -/
theorem laplacian_wave {B : Fin 3 → M → Mat}
    (he : ∀ p a, -lapField C (matrices B) p a = curl C (matrices C.spatialA) p a) (p : M)
    (a : Fin 3 × Fin 4 × Fin 4) : lapField C (waveField C (matrices B)) p a =
      -waveField C (curl C (matrices C.spatialA)) p a -
        operatorComm C.box C.lap (fun q => matrices B q a) p := by
  have hA : SmoothArray I (matrices C.spatialA) := fun a => C.smooth_A a.1.succ a.2.1 a.2.2
  have hl : C.lap (fun q => matrices B q a) = fun q => -curl C (matrices C.spatialA) q a :=
    funext fun q => (neg_eq_iff_eq_neg.mp (he q a))
  have hb : C.box (C.lap fun q => matrices B q a) p =
      -C.box (fun q => curl C (matrices C.spatialA) q a) p := by
    rw [hl]
    exact box_neg C (hA.curl a) p
  change C.lap (C.box fun q => matrices B q a) p =
    -C.box (fun q => curl C (matrices C.spatialA) q a) p -
      (C.box (C.lap fun q => matrices B q a) p - C.lap (C.box fun q => matrices B q a) p)
  rw [hb]
  ring

end Generating

end Curvature.Recovery
