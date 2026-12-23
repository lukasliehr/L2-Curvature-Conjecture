import Curvature.Connection.Connection.Lowered
import Curvature.Optical.Lapse.Labels.Frame
import Curvature.Optical.Lapse.Leaf.Entries
import Curvature.Strategy.Framed.Basic

/-!
# The framed product of a connection setting in global labels

For `st:fm039-2:graph-connection-bounds` and `st:fm154-4:normal-data`. A normal product with
labels in ℝ³ turns the metric and the adapted frame of a connection setting into a framed normal
product. The vacuum equation, maximality, the Coulomb condition, the entries of the connection
and of the curvature, and the frame derivatives of scalars transfer, at both caps too.
-/

open Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Labels

open Bel (ChartPoint ChartSpace ChartSmooth)
open Connection (lower sign)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {F : ℝ × X → M} {s : ℝ}
    {h₀ : 0 < s} (P : NormalLapse.Product (V := X) I g (Time.Domain.closedInterval h₀) t F)
    (C : Connection.Setting I g t) {z : ChartPoint}

/-- The metric and the frame of the setting in the coordinates `(t,x) ↦ F(t,x)`. -/
def framed : Framed s where
  toFields := fields I g t F C.frame s
  length := h₀
  n_pos _ := n_pos P _
  smooth_n := n_smooth P
  smooth_g := g_smooth P
  symmetric _ hz := g_symm P hz
  positive hz := g_pos P hz
  ortho _ hz := ortho P C.orthonormal hz
  adapted _ hz := adapted P C.first hz
  smooth_e := frame_smooth P C.smooth

variable {P C}

theorem e_push (hz : z ∈ slab s) (μ : Fin 4) :
    push I g t F z ((framed P C).e μ z) = C.e μ (F z) := frame_push P hz μ

/-- The connection matrices of the setting, in the labels. -/
theorem A_push (hz : z ∈ slab s) (μ : Fin 4) : (framed P C).A μ z = C.A μ (F z) := by
  ext i j
  refine (Aform_push P C.smooth hz _ i j).trans ?_
  exact congrArg (fun v => (C.frame (F z)).repr
    (P.metric.toSmoothMetric.vectorDerivative (fun p => C.frame p j) (F z) v) i) (e_push hz μ)

theorem conn_push (hz : z ∈ slab s) (μ α β : Fin 4) :
    (framed P C).conn μ α β z = lower (C.A μ (F z)) α β :=
  congrArg (fun U => lower U α β) (A_push hz μ)

/-- The entries of the curvature, in the labels. -/
theorem R_push (hz : z ∈ slab s) (a : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (framed P C).R a z = P.metric.toSmoothMetric.four (F z) (C.e a.1 (F z)) (C.e a.2.1 (F z))
      (C.e a.2.2.1 (F z)) (C.e a.2.2.2 (F z)) := by
  refine (four_push P hz _ _ _ _).trans ?_
  have h := e_push (P := P) (C := C) hz
  change P.metric.toSmoothMetric.four (F z) (push I g t F z ((framed P C).e a.1 z))
    (push I g t F z ((framed P C).e a.2.1 z)) (push I g t F z ((framed P C).e a.2.2.1 z))
    (push I g t F z ((framed P C).e a.2.2.2 z)) = _
  rw [h,h,h,h]

/-- Frame derivatives of a smooth scalar, in the labels. -/
theorem D_push {φ : M → ℝ} (hφ : SmoothScalar I φ) {f : ChartPoint → ℝ}
    (hf : ∀ y ∈ slab s, f y = φ (F y)) (hz : z ∈ slab s) (μ : Fin 4) :
    fderivWithin ℝ f (slab s) z ((framed P C).e μ z) = Connection.D I (C.e μ) φ (F z) := by
  rw [fderivWithin_congr hf (hf z hz),scalar_deriv P hφ hz,e_push hz]
  rfl

/-- The product is a vacuum in the labels. -/
theorem vacuum (hv : C.metric.Vacuum) : (framed P C).Vacuum := by
  intro z hz Y Z
  have h := (C.metric.toSmoothMetric.signed_traces (p := F z) (b := C.frame (F z)) (ε := sign)
    Connection.sign_mul (C.gram (F z))).1 (push I g t F z Y) (push I g t F z Z)
  have h₀ : C.metric.toSmoothMetric.ricciValue (F z) (push I g t F z Y) (push I g t F z Z) = 0 := by
    change C.metric.toSmoothMetric.ricciJet 0 (F z) _ = 0
    rw [hv]
    rfl
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (sign i * ·) ?_) (h.symm.trans h₀)
  refine (four_push P hz _ _ _ _).trans ?_
  exact congrArg (fun v => P.metric.toSmoothMetric.four (F z) v (push I g t F z Y) v
    (push I g t F z Z)) (e_push (P := P) (C := C) hz i)

/-- The leaves are maximal in the labels. -/
theorem maximal : (framed P C).Maximal := by
  intro z hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (C.maximal (F z))
  have he : push I g t F z (0,((framed P C).e i.succ z).2) = C.e i.succ (F z) := by
    rw [← (framed P C).e_succ hz i]
    exact e_push hz _
  refine (k_push P hz _ _).trans ?_
  exact congrArg (fun v => P.metric.toSmoothMetric.secondForm t (F z) v v) he

/-- The Coulomb condition in the labels. -/
theorem coulomb (hc : C.Coulomb) : (framed P C).Coulomb := by
  intro z hz j l
  refine Eq.trans ?_ (C.coulomb_lower.mp hc (F z) j l)
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_)
  · exact D_push ((SmoothScalar.constant (sign j.succ)).mul (C.smooth_A i.succ j.succ l.succ))
      (fun y hy => conn_push hy _ _ _) hz _
  · rw [conn_push hz,conn_push hz]

end Curvature.Optical.Lapse.Labels
