import Curvature.Einstein.State.Primitive
import Curvature.Einstein.State.Composition

/-!
# Bounded spatial jets of the metric

For Lemma 27.34 only the increment is integrated in a Sobolev space.
The undifferentiated initial value is bounded by compactness of the
coefficient region. For every positive spatial order we remove one
direction and use the corresponding spatial row of the state.

See `st:fd029-3:state`, `st:fd029-3:jet-products`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode)

variable {T t : ℝ} {K L : Region} {G : Field E} {U V Y : Field State} {k : ℕ∞}

theorem Curve.of_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {u : Field W} {I : Set ℝ} {l : ℕ∞}
    (h : Curve I k u) (hl : l ≤ k) : Curve I l u :=
  ⟨h.continuous,fun m => ⟨h.atOrder m,(h.regular m).of_le (by exact_mod_cast hl),
    fun _ ht => h.represents m ht⟩⟩

namespace StatePath
variable (h : StatePath K L T G U)
include h

theorem zero_mem : (0:ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr h.time.le,h.time.le⟩

theorem increment {t : ℝ} (ht : t ∈ Icc (-T) T) :
    G t - G 0 = primitive (velocity U) t := by
  funext x
  exact sub_eq_of_eq_add' (congrFun (h.integral t ht) x)

theorem smooth_space (ht : t ∈ Icc (-T) T) : ContDiff ℝ ∞ (G t) := by
  rw [h.integral t ht]
  exact h.initial.add (((h.state.linear (Reduction.row 0)).integral h.time).smooth ht)

theorem time_derivative (ht : t ∈ Icc (-T) T) (x : Domain) :
    HasDerivWithinAt (fun s => G s x) (velocity U t x) (Icc (-T) T) t := by
  have H := (h.state.linear (Reduction.row 0)).primitive_deriv ht x
  exact (H.const_add (G 0 x)).congr_of_mem (fun s hs => congrFun (h.integral s hs) x) ht

theorem initial_bound : ∃ C : ℝ, ∀ x, ‖G 0 x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (Reduction.region_compact L).exists_bound_of_continuousOn
    (continuousOn_id (α := E))
  exact ⟨C,fun x => hC (G 0 x) (h.values 0 h.zero_mem x)⟩

theorem value (hu : Curve (Icc (-T) T) k U) : BCPath (Icc (-T) T) k G := by
  obtain ⟨C,hC⟩ := h.initial_bound
  let G₀ := BoundedContinuousFunction.ofNormedAddCommGroup (G 0) h.initial.continuous C hC
  have hv : Curve (Icc (-T) T) k (velocity U) := hu.linear (Reduction.row 0)
  obtain ⟨w,hw,he⟩ := ((hv.integral h.time).of_le (le_add_of_nonneg_right
    (zero_le_one : (0:ℕ∞) ≤ 1))).boundedValue
  refine ⟨fun t => G₀ + w t,contDiffOn_const.add hw,fun t ht => ?_⟩
  funext x
  exact (congrArg (G 0 x + ·) (congrFun (he t ht) x)).trans (congrFun (h.integral t ht) x).symm

theorem spatial_row (i : Fin 3) (ht : t ∈ Icc (-T) T) :
    jets (Mixed.unitIndex i) G t = fun x => Reduction.row i.succ (U t x) := by
  funext x
  simp only [jets,Mixed.derivs_axis,Weighted.coordinateDirections_unit,Sobolev.directional]
  exact (h.gradient t ht x).2 i

theorem boundedJets (hu : Curve (Icc (-T) T) k U) :
    BoundedJets (Icc (-T) T) k G := by
  refine ⟨fun _ ht => h.smooth_space ht, fun α => ?_⟩
  induction α using Mixed.index_induction with
  | base =>
    have he : jets 0 G = G := funext fun _ => Mixed.derivs_zero _ _
    rw [he]
    exact h.value hu
  | step α i _ =>
    have H := (hu.linear (Reduction.row i.succ)).boundedJets.bounded α
    apply H.congr
    intro t ht x
    have e := derivs_repeated (h.smooth_space ht) α (Mixed.unitIndex i)
    rw [add_comm] at e
    change Mixed.derivs axis α (fun y => Reduction.row i.succ (U t y)) x = _
    rw [← h.spatial_row i ht]
    exact congrFun e x

end StatePath

end Curvature.Einstein.Iteration
