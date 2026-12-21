import Curvature.Measure.Coarea.SpacetimeChart.Existence
import Curvature.Geometry.Time.Ends
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The level charts (t,y) in a half-space model

For st:coarea:spacetime-chart, the atlas on the u-level has three
coordinates. Only the half-space model uses an inward time variable.
The underlying spacetime chart retains increasing physical time.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


abbrev Sheet {M : Type*} (u : M → ℝ) (s : ℝ) := {q : M // u q = s}
abbrev SheetModel := EuclideanSpace ℝ (Fin 3)
abbrev SheetHalf := EuclideanHalfSpace 3

def packLevel : (ℝ × Plane) ≃L[ℝ] SheetModel :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 (Fin.cons y.1 (fun i : Fin 2 => y.2 i))
      invFun := fun x => (x 0,WithLp.toLp 2 (fun i => x i.succ))
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        ext i
        cases i using Fin.cases <;> rfl
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases <;> rfl
      map_smul' := by
        intro a y
        ext i
        cases i using Fin.cases <;> rfl }

structure Inward (J : Time.Domain) (r : ℝ) where
  sign : ℝ
  offset : ℝ
  unit : sign * sign = 1
  U : Set ℝ
  isOpen : IsOpen U
  mem : r ∈ U
  side : ∀ t ∈ U, 0 ≤ sign * t + offset ↔ t ∈ J.carrier
  boundary : sign * r + offset = 0 ↔ r ∉ interior J.carrier

theorem inward_exists {J : Time.Domain} {r : ℝ} (hr : r ∈ J.carrier) :
    Nonempty (Inward J r) := by
  obtain ⟨a,ha,b,hb,hab⟩ := J.proper
  by_cases hi : r ∈ interior J.carrier
  · refine ⟨⟨1,1-r,one_mul _,interior J.carrier ∩ Ioi (r-1),
      isOpen_interior.inter isOpen_Ioi,⟨hi,by simp⟩,?_,?_⟩⟩
    · intro t ht
      exact iff_of_true (by have : r-1 < t := ht.2; linarith) (interior_subset ht.1)
    · exact iff_of_false (by linarith) (not_not.mpr hi)
  have he : IsLeast J.carrier r ∨ IsGreatest J.carrier r := by
    by_contra he
    have H := J.interior_iff (⟨r,hr⟩ : J)
    rw [J.mem_lowerEnd_iff,J.mem_upperEnd_iff,← not_or] at H
    exact hi (H.mpr he)
  rcases he with hl | hu
  · refine ⟨⟨1,-r,one_mul _,Iio b,isOpen_Iio,(hl.2 ha).trans_lt hab,?_,by simp [hi]⟩⟩
    intro t ht
    rw [one_mul,← sub_eq_add_neg,sub_nonneg]
    exact ⟨fun h => J.connected.out hr hb ⟨h,le_of_lt ht⟩,fun h => hl.2 h⟩
  · refine ⟨⟨-1,r,by norm_num,Ioi a,isOpen_Ioi,hab.trans_le (hu.2 hb),?_,by simp [hi]⟩⟩
    intro t ht
    rw [neg_one_mul,neg_add_eq_sub,sub_nonneg]
    exact ⟨fun h => J.connected.out ha hr ⟨le_of_lt ht,h⟩,fun h => hu.2 h⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {s : ℝ} {D : E ≃L[ℝ] (ℝ × ℝ) × Plane}
    {p : Sheet u s}

structure SheetPatch (I : ModelWithCorners ℝ E H) (J : Time.Domain) (t : M → ℝ)
    {u : M → ℝ} {s : ℝ} (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (p : Sheet u s) where
  X : SpacetimeChart I J t u D
  mem : p.val ∈ X.target
  axis : Inward J (t p.val)

namespace SheetPatch
variable (C : SheetPatch I J t D p)

def into (v : E) : SheetModel :=
  packLevel (C.axis.sign * (D v).1.1 + C.axis.offset,(D v).2)

def out (w : SheetModel) : E :=
  D.symm ((C.axis.sign * ((packLevel.symm w).1 - C.axis.offset),s),(packLevel.symm w).2)

theorem into_zero (v : E) : C.into v 0 = C.axis.sign * timeRow D v + C.axis.offset := rfl

theorem into_smooth : ContDiff ℝ ∞ C.into := by
  unfold into
  fun_prop

theorem out_smooth : ContDiff ℝ ∞ C.out := by
  unfold out
  fun_prop

theorem label_out (w : SheetModel) : labelRow D (C.out w) = s := by
  change (D (C.out w)).1.2 = _
  rw [out,D.apply_symm_apply]

theorem out_into {v : E} (hv : labelRow D v = s) : C.out (C.into v) = v := by
  change (D v).1.2 = s at hv
  rw [out,into,packLevel.symm_apply_apply]
  simp only [add_sub_cancel_right,← mul_assoc,C.axis.unit,one_mul,← hv,Prod.mk.eta,
    D.symm_apply_apply]

theorem into_out (w : SheetModel) : C.into (C.out w) = w := by
  rw [out,into,D.apply_symm_apply]
  simp only [← mul_assoc,C.axis.unit,one_mul,sub_add_cancel,Prod.mk.eta,
    packLevel.apply_symm_apply]

def source : Set (Sheet u s) :=
  Subtype.val ⁻¹' (C.X.target ∩ t ⁻¹' C.axis.U)

def W : Set SheetModel := C.out ⁻¹' (C.X.W ∩ timeRow D ⁻¹' C.axis.U)

def target : Set SheetHalf := Subtype.val ⁻¹' C.W

theorem open_W : IsOpen C.W :=
  (C.X.open_W.inter (C.axis.isOpen.preimage (timeRow D).continuous)).preimage C.out_smooth.continuous

theorem target_valid {w : SheetHalf} (hw : w ∈ C.target) : C.out w.val ∈ C.X.source := by
  rw [C.X.source_eq]
  refine ⟨hw.1,(C.axis.side _ hw.2).mp ?_⟩
  rw [← C.into_zero,C.into_out]
  exact w.property

theorem source_valid {q : Sheet u s} (hq : q ∈ C.source) :
    0 ≤ C.into (C.X.invFun q.val) 0 := by
  rw [C.into_zero,C.X.inv_time hq.1,C.axis.side _ hq.2]
  have hw := C.X.map_target' hq.1
  rw [C.X.source_eq] at hw
  exact (C.X.inv_time hq.1) ▸ hw.2

open Classical in
def forward (q : Sheet u s) : SheetHalf :=
  if h : q ∈ C.source then ⟨C.into (C.X.invFun q.val),C.source_valid h⟩ else 0

open Classical in
def inverse (w : SheetHalf) : Sheet u s :=
  if h : w ∈ C.target then ⟨C.X.toFun (C.out w.val),
    (C.X.label _ (C.target_valid h)).trans (C.label_out w.val)⟩ else p

theorem forward_apply {q : Sheet u s} (hq : q ∈ C.source) :
    (C.forward q).val = C.into (C.X.invFun q.val) := by rw [forward,dif_pos hq]

theorem inverse_apply {w : SheetHalf} (hw : w ∈ C.target) :
    (C.inverse w).val = C.X.toFun (C.out w.val) := by rw [inverse,dif_pos hw]

theorem out_inv {q : Sheet u s} (hq : q ∈ C.source) :
    C.out (C.into (C.X.invFun q.val)) = C.X.invFun q.val :=
  C.out_into ((C.X.inv_label hq.1).trans q.property)

theorem forward_target {q : Sheet u s} (hq : q ∈ C.source) : C.forward q ∈ C.target := by
  change C.out (C.forward q).val ∈ C.X.W ∩ timeRow D ⁻¹' C.axis.U
  rw [C.forward_apply hq,C.out_inv hq,mem_inter_iff,mem_preimage,C.X.inv_time hq.1]
  have hw := C.X.map_target' hq.1
  rw [C.X.source_eq] at hw
  exact ⟨hw.1,hq.2⟩

theorem inverse_source {w : SheetHalf} (hw : w ∈ C.target) : C.inverse w ∈ C.source := by
  rw [source,mem_preimage,C.inverse_apply hw,mem_inter_iff,mem_preimage,C.X.time _ (C.target_valid hw)]
  exact ⟨C.X.map_source' (C.target_valid hw),hw.2⟩

def chart (ht : Continuous t) : OpenPartialHomeomorph (Sheet u s) SheetHalf where
  toFun := C.forward
  invFun := C.inverse
  source := C.source
  target := C.target
  map_source' _ := C.forward_target
  map_target' _ := C.inverse_source
  left_inv' := by
    intro q hq
    apply Subtype.ext
    rw [C.inverse_apply (C.forward_target hq),C.forward_apply hq,C.out_inv hq,C.X.right_inv' hq.1]
  right_inv' := by
    intro w hw
    apply Subtype.ext
    rw [C.forward_apply (C.inverse_source hw),C.inverse_apply hw,
      C.X.left_inv' (C.target_valid hw),C.into_out]
  open_source := (C.X.target_open.inter (C.axis.isOpen.preimage ht)).preimage continuous_subtype_val
  open_target := C.open_W.preimage continuous_subtype_val
  continuousOn_toFun := by
    have hi : Topology.IsEmbedding (fun x : SheetHalf => x.val) := Topology.IsEmbedding.subtypeVal
    rw [hi.continuousOn_iff]
    exact (C.into_smooth.continuous.comp_continuousOn
      (C.X.coordinates.continuousOn.comp continuous_subtype_val.continuousOn
        (fun _ hz => hz.1))).congr (fun _ h => C.forward_apply h)
  continuousOn_invFun := by
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact (C.X.parametrization.continuousOn.comp
      (C.out_smooth.continuous.comp continuous_subtype_val).continuousOn
        (fun _ hw => C.target_valid hw)).congr (fun _ h => C.inverse_apply h)

end SheetPatch
end Curvature.Coarea
