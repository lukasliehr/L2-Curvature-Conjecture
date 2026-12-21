import Curvature.Measure.Coarea.Background.Volume
import Curvature.Harmonic.Chart
import Curvature.Sobolev.ThreeSmooth

/-!
# Coordinate cubes with all choices of endpoints

For `st:harnack:poincare`, an arbitrary intermediate set between
the open and closed boxes has the same restricted volume and closure.
In particular no argument about intersections of the six faces is
needed separately.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity
open Harmonic (X)

structure Cube where
  left : Fin 3 → ℝ
  side : ℝ
  pos : 0 < side

namespace Cube
variable (Q : Cube)

def right (i : Fin 3) := Q.left i + Q.side
def box := {x : X | ∀ i, Q.left i < x i ∧ x i < Q.right i}
def closed := {x : X | ∀ i, Q.left i ≤ x i ∧ x i ≤ Q.right i}
def interval (i : Fin 3) := Icc (Q.left i) (Q.right i)
def μ := (volume : Measure X).restrict Q.closed
def ν (i : Fin 3) := (volume : Measure ℝ).restrict (Q.interval i)

theorem left_lt_right (i : Fin 3) : Q.left i < Q.right i := lt_add_of_pos_right _ Q.pos

theorem subset : Q.box ⊆ Q.closed :=
  fun _ h i => ⟨(h i).1.le,(h i).2.le⟩

theorem nonempty : Q.box.Nonempty :=
  ⟨WithLp.toLp 2 fun i => Q.left i + Q.side/2, by
    intro i
    change Q.left i < Q.left i + Q.side/2 ∧ Q.left i + Q.side/2 < Q.left i + Q.side
    constructor <;> linarith [Q.pos]⟩

private abbrev coords := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)

theorem box_eq : Q.box = coords ⁻¹' (univ.pi fun i => Ioo (Q.left i) (Q.right i)) := by
  ext x
  simp [box,Set.mem_pi,Ioo,coords]
  rfl

theorem closed_eq : Q.closed = coords ⁻¹' Icc Q.left Q.right := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
    fun h i => ⟨h.1 i,h.2 i⟩⟩

theorem isOpen : IsOpen Q.box := by
  rw [Q.box_eq]
  exact (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).preimage coords.continuous

theorem compact : IsCompact Q.closed := by
  rw [Q.closed_eq]
  exact coords.isCompact_preimage.mpr isCompact_Icc

theorem closure_box : closure Q.box = Q.closed := by
  rw [Q.box_eq,← coords.isOpenMap.preimage_closure_eq_closure_preimage coords.continuous,
    closure_pi_set,Q.closed_eq]
  simp_rw [fun i => closure_Ioo (Q.left_lt_right i).ne,pi_univ_Icc]

theorem closure_of_between {S : Set X} (h : Q.box ⊆ S) (h' : S ⊆ Q.closed) :
    closure S = Q.closed :=
  (closure_minimal h' Q.compact.isClosed).antisymm
    (Q.closure_box ▸ closure_mono h)

theorem volume_closed : volume Q.closed = ENNReal.ofReal (Q.side^3) := by
  rw [closed,Coarea.box_volume]
  simp [right,ENNReal.ofReal_pow Q.pos.le]

theorem volume_box : volume Q.box = ENNReal.ofReal (Q.side^3) := by
  rw [box,Coarea.open_box_volume]
  simp [right,ENNReal.ofReal_pow Q.pos.le]

theorem ae_closed {S : Set X} (h : Q.box ⊆ S) (h' : S ⊆ Q.closed) :
    S =ᵐ[volume] Q.closed := by
  have he : Q.box =ᵐ[volume] Q.closed :=
    ae_eq_of_subset_of_measure_ge Q.subset (by rw [Q.volume_box,Q.volume_closed])
      Q.isOpen.measurableSet.nullMeasurableSet Q.compact.measure_lt_top.ne
  filter_upwards [he] with x hx
  exact propext ⟨fun hs => h' hs,fun hx' => h (Eq.mpr hx hx')⟩

theorem restrict {S : Set X} (h : Q.box ⊆ S) (h' : S ⊆ Q.closed) :
    volume.restrict S = Q.μ :=
  Measure.restrict_congr_set (Q.ae_closed h h')

theorem volume_interval (i : Fin 3) : volume (Q.interval i) = ENNReal.ofReal Q.side := by
  rw [interval,Real.volume_Icc,right,add_sub_cancel_left]

instance finite : IsFiniteMeasure Q.μ := isFiniteMeasure_restrict.mpr Q.compact.measure_lt_top.ne
instance finite_interval (i : Fin 3) : IsFiniteMeasure (Q.ν i) :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne

theorem mass : Q.μ.real univ = Q.side^3 := by
  rw [Measure.real,μ,Measure.restrict_apply_univ,Q.volume_closed,
    ENNReal.toReal_ofReal (pow_nonneg Q.pos.le _)]

theorem width (i : Fin 3) : (Q.ν i).real univ = Q.side := by
  rw [Measure.real,ν,Measure.restrict_apply_univ,Q.volume_interval,ENNReal.toReal_ofReal Q.pos.le]

theorem ae_mem : ∀ᵐ x ∂Q.μ, x ∈ Q.closed := ae_restrict_mem Q.compact.measurableSet

theorem ae_interval (i : Fin 3) : ∀ᵐ t ∂Q.ν i, t ∈ Q.interval i :=
  ae_restrict_mem measurableSet_Icc

theorem exists_inside {U : Set X} (ho : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ Q : Cube, x ∈ Q.box ∧ Q.closed ⊆ U := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp ho x hx
  let d := r/4
  let Q : Cube := ⟨fun i => x i - d,2*d,by unfold d; positivity⟩
  have hd : 0 < d := by unfold d; positivity
  refine ⟨Q,fun i => ?_,fun y hy => hu ?_⟩
  · change x i - d < x i ∧ x i < x i - d + 2*d
    constructor <;> linarith
  · rw [mem_ball,dist_eq_norm]
    have hb (i : Fin 3) : ‖(y-x) i‖ ≤ d := by
      have hh : x i - d ≤ y i ∧ y i ≤ x i - d + 2*d := hy i
      rw [PiLp.sub_apply,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hh : ‖y-x‖ ≤ ∑ i, ‖(y-x) i‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    apply (hh.trans (Finset.sum_le_sum (fun i _ => hb i))).trans_lt
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold d
    norm_num
    linarith

end Cube
end Curvature.Green.Capacity
