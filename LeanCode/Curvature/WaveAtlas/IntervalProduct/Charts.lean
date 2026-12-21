import Curvature.Geometry.Time
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A single half-line model for all time windows

Lemma `st:fm203-1:interval-product`. Use the original inward charts
at included endpoints. Translate a middle chart to positive model
coordinates. These translations have derivative one. All transitions
extend to affine maps of the full real line.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Time

abbrev HalfLine := ↥(Ici (0:ℝ))

def halfModel : ModelWithCorners ℝ ℝ HalfLine where
  toFun := Subtype.val
  invFun x := ⟨max x 0,le_max_right x 0⟩
  source := univ
  target := Ici 0
  map_source' x _ := x.property
  map_target' _ _ := mem_univ _
  left_inv' x _ := Subtype.ext (max_eq_left x.property)
  right_inv' _ h := max_eq_left h
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [Subtype.range_val]
    exact convex_Ici _
  nonempty_interior' := by
    rw [Subtype.range_val,interior_Ici]
    exact nonempty_Ioi
  continuous_toFun := continuous_subtype_val
  continuous_invFun := (continuous_id.max continuous_const).subtype_mk _

theorem range_halfModel : range halfModel = Ici (0:ℝ) := Subtype.range_val

namespace Chart

variable {J : Domain} (C : Chart J)

def offset : Chart J → ℝ
  | .middle a _ _ => 1 - a.val
  | _ => 0

def into (x : ℝ) := C.forward x + C.offset
def out (x : ℝ) := C.backward (x - C.offset)

theorem into_smooth : ContDiff ℝ ∞ C.into := C.forward_smooth.add contDiff_const

theorem out_smooth : ContDiff ℝ ∞ C.out :=
  C.backward_smooth.comp (contDiff_id.sub contDiff_const)

theorem into_deriv (x : ℝ) : HasDerivAt C.into C.timeTangent x :=
  (C.forward_deriv x).add_const _

@[simp] theorem into_out (x : ℝ) : C.into (C.out x) = x := by
  simp [into,out]

@[simp] theorem out_into (x : ℝ) : C.out (C.into x) = x := by
  simp [into,out]

theorem into_nonneg {s : J} (hs : s ∈ C.source) : 0 ≤ C.into s.val := by
  cases C with
  | middle a b h =>
    have he : a.val < s.val := hs.1
    change 0 ≤ s.val + (1-a.val)
    linarith
  | lower a b ha hab =>
    change 0 ≤ s.val - a.val + 0
    simpa using sub_nonneg.mpr (show a.val ≤ s.val from (J.lowerEnd_iff a).mp ha s)
  | upper a b hb hab =>
    change 0 ≤ b.val - s.val + 0
    simpa using sub_nonneg.mpr (show s.val ≤ b.val from (J.upperEnd_iff b).mp hb s)

theorem zero_iff {s : J} (hs : s ∈ C.source) :
    C.into s.val = 0 ↔ s.val ∈ J.ends := by
  rw [J.ends_iff]
  cases C with
  | middle a b h =>
    have h₁ : a.val < s.val := hs.1
    have h₂ : s.val < b.val := hs.2
    change s.val + (1-a.val) = 0 ↔ _
    exact iff_of_false (by linarith) (fun hh => hh.elim
      (fun he => (not_le_of_gt h₁) (he.2 a.property))
      (fun he => (not_le_of_gt h₂) (he.2 b.property)))
  | lower a b ha hab =>
    have hh := (J.mem_lowerEnd_iff a).mp ha
    change s.val - a.val + 0 = 0 ↔ _
    rw [add_zero,sub_eq_zero]
    exact ⟨fun h => .inl (h.symm ▸ hh),fun h => h.elim (fun h => h.unique hh)
      (fun h => False.elim ((not_le_of_gt (show s.val < b.val from hs)) (h.2 b.property)))⟩
  | upper a b hb hab =>
    have hh := (J.mem_upperEnd_iff b).mp hb
    change b.val - s.val + 0 = 0 ↔ _
    rw [add_zero,sub_eq_zero]
    exact ⟨fun h => .inr (h ▸ hh),fun h => h.elim
      (fun h => False.elim ((not_le_of_gt (show a.val < s.val from hs)) (h.2 a.property)))
      (fun h => hh.unique h)⟩

private def halfInverse (v : HalfLine) : J := by
  classical
  exact if h : C.out v.val ∈ J.carrier then ⟨_,h⟩ else Classical.arbitrary _

private theorem halfInverse_val {v : HalfLine} (hv : v.val - C.offset ∈ C.target) :
    (C.halfInverse v).val = C.out v.val := by
  rw [halfInverse,dif_pos (show C.out v.val ∈ J.carrier from (C.backward_source hv).choose)]

private theorem target_open :
    IsOpen ((fun v : HalfLine => v.val - C.offset) ⁻¹' C.target) := by
  cases C with
  | middle a b h => exact isOpen_Ioo.preimage (continuous_subtype_val.sub continuous_const)
  | lower a b _ _ | upper a b _ _ =>
    change IsOpen ((fun v : HalfLine => v.val - 0) ⁻¹' Ico 0 (b.val-a.val))
    simp only [sub_zero]
    have hh : (Subtype.val : HalfLine → ℝ) ⁻¹' Ico 0 (b.val-a.val) = Subtype.val ⁻¹' Iio (b.val-a.val) :=
      Set.ext fun s => ⟨fun h => h.2,fun h => ⟨s.property,h⟩⟩
    rw [hh]
    exact isOpen_Iio.preimage continuous_subtype_val

def halfChart : OpenPartialHomeomorph J HalfLine where
  source := C.source
  target := (fun v => v.val - C.offset) ⁻¹' C.target
  toFun s := ⟨max (C.into s.val) 0,le_max_right (C.into s.val) 0⟩
  invFun := C.halfInverse
  map_source' := by
    intro s hs
    change max (C.into s.val) 0 - C.offset ∈ C.target
    rw [max_eq_left (C.into_nonneg hs),into,add_sub_cancel_right]
    exact C.forward_target hs
  map_target' := by
    intro v hv
    obtain ⟨h,hh⟩ := C.backward_source (show v.val - C.offset ∈ C.target from hv)
    exact (show (⟨_,h⟩ : J) = C.halfInverse v from Subtype.ext (C.halfInverse_val hv).symm) ▸ hh
  left_inv' := by
    intro s hs
    let v : HalfLine := ⟨max (C.into s.val) 0,le_max_right (C.into s.val) 0⟩
    have he : v.val = C.into s.val := max_eq_left (C.into_nonneg hs)
    have hv : v.val - C.offset ∈ C.target := by
      rw [he,into,add_sub_cancel_right]
      exact C.forward_target hs
    exact Subtype.ext ((C.halfInverse_val hv).trans ((congrArg C.out he).trans (C.out_into _)))
  right_inv' := by
    intro v hv
    apply Subtype.ext
    change max (C.into (C.halfInverse v).val) 0 = v.val
    rw [C.halfInverse_val hv,C.into_out,max_eq_left v.property]
  open_source := C.open_source
  open_target := C.target_open
  continuousOn_toFun := (((C.into_smooth.continuous.comp continuous_subtype_val).max
    continuous_const).subtype_mk _).continuousOn
  continuousOn_invFun := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact (C.out_smooth.continuous.comp continuous_subtype_val).continuousOn.congr
      fun _ hv => C.halfInverse_val hv

theorem half_forward {s : J} (hs : s ∈ C.source) : (C.halfChart s).val = C.into s.val :=
  max_eq_left (C.into_nonneg hs)

theorem half_backward {v : HalfLine} (hv : v ∈ C.halfChart.target) :
    (C.halfChart.symm v).val = C.out v.val := C.halfInverse_val hv

end Chart
end Curvature.Time
