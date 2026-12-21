import Curvature.Geometry.Time.Regularity
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Affine charts on time intervals

For `st:zp-s208:intervals`, the chart on an open subinterval takes
values in the whole real line. The charts at attained ends both use
the nonnegative half-line. All maps and inverses have affine extensions
to the ambient real line, including through either face.
-/

open Filter Set Topology
open scoped ContDiff
noncomputable section

namespace Curvature.Time

/-- All the permitted choices of endpoints for each type of time chart. -/
inductive Chart (J : Domain)
  | middle (a b : J) (hab : a < b)
  | lower (a b : J) (ha : a ∈ J.lowerEnd) (hab : a < b)
  | upper (a b : J) (hb : b ∈ J.upperEnd) (hab : a < b)

namespace Chart

variable {J : Domain}

def source : Chart J → Set J
  | .middle a b _ => Ioo a b
  | .lower _ b _ _ => Iio b
  | .upper a _ _ _ => Ioi a

def model : Chart J → Set ℝ
  | .middle .. => univ
  | .lower .. | .upper .. => Ici 0

def target : Chart J → Set ℝ
  | .middle a b _ => Ioo a.val b.val
  | .lower a b _ _ | .upper a b _ _ => Ico 0 (b.val - a.val)

def forward : Chart J → ℝ → ℝ
  | .middle .. => id
  | .lower a _ _ _ => fun t => t - a.val
  | .upper _ b _ _ => fun t => b.val - t

def backward : Chart J → ℝ → ℝ
  | .middle .. => id
  | .lower a _ _ _ => fun t => t + a.val
  | .upper _ b _ _ => fun t => b.val - t

/-- The coordinate of the time tangent increasing at unit real speed. -/
def timeTangent : Chart J → ℝ
  | .middle .. | .lower .. => 1
  | .upper .. => -1

theorem lower_source (a b : J) (ha : a ∈ J.lowerEnd) (hab : a < b) :
    (lower a b ha hab).source = Ico a b := by
  ext s
  exact ⟨fun h => ⟨(J.lowerEnd_iff a).mp ha s,h⟩, fun h => h.2⟩

theorem upper_source (a b : J) (hb : b ∈ J.upperEnd) (hab : a < b) :
    (upper a b hb hab).source = Ioc a b := by
  ext s
  exact ⟨fun h => ⟨h,(J.upperEnd_iff b).mp hb s⟩, fun h => h.1⟩

variable (C : Chart J)

theorem open_source : IsOpen C.source := by
  cases C with
  | middle => exact isOpen_Ioo
  | lower => exact isOpen_Iio
  | upper => exact isOpen_Ioi

theorem source_connected : OrdConnected C.source := by
  cases C with
  | middle => exact ordConnected_Ioo
  | lower => exact ordConnected_Iio
  | upper => exact ordConnected_Ioi

theorem source_nonempty : C.source.Nonempty := by
  cases C with
  | middle a b hab =>
    obtain ⟨x,ha,hb⟩ := exists_between (show a.val < b.val from hab)
    exact ⟨⟨x,J.connected.out a.property b.property ⟨ha.le,hb.le⟩⟩,ha,hb⟩
  | lower a b _ hab => exact ⟨a,hab⟩
  | upper a b _ hab => exact ⟨b,hab⟩

def window : Interval.Window J.toInterval :=
  ⟨C.source,C.source_nonempty,C.source_connected,C.open_source⟩

theorem cover (s : J) : ∃ C : Chart J, s ∈ C.source := by
  by_cases hl : s ∈ J.lowerEnd
  · obtain ⟨b,hb⟩ := (J.not_upperEnd_iff s).mp (disjoint_left.mp J.ends_disjoint hl)
    exact ⟨.lower s b hl hb,hb⟩
  obtain ⟨a,ha⟩ := (J.not_lowerEnd_iff s).mp hl
  by_cases hu : s ∈ J.upperEnd
  · exact ⟨.upper a s hu ha,ha⟩
  obtain ⟨b,hb⟩ := (J.not_upperEnd_iff s).mp hu
  exact ⟨.middle a b (ha.trans hb),ha,hb⟩

theorem target_uniqueDiff : UniqueDiffOn ℝ C.target := by
  cases C with
  | middle => exact uniqueDiffOn_Ioo _ _
  | lower | upper => exact uniqueDiffOn_Ico _ _

private theorem open_half (c : ℝ) :
    IsOpen ((Subtype.val : Ici (0:ℝ) → ℝ) ⁻¹' Ico 0 c) := by
  have he : (Subtype.val : Ici (0:ℝ) → ℝ) ⁻¹' Ico 0 c = Subtype.val ⁻¹' Iio c :=
    Set.ext fun s => ⟨fun h => h.2,fun h => ⟨s.property,h⟩⟩
  rw [he]
  exact isOpen_Iio.preimage continuous_subtype_val

theorem open_target : IsOpen ((Subtype.val : C.model → ℝ) ⁻¹' C.target) := by
  cases C with
  | middle => exact isOpen_Ioo.preimage continuous_subtype_val
  | lower | upper => exact open_half _

theorem forward_model (s : J) : C.forward s.val ∈ C.model := by
  cases C with
  | middle => exact mem_univ _
  | lower a b ha _ => exact sub_nonneg.mpr (show a.val ≤ s.val from (J.lowerEnd_iff a).mp ha s)
  | upper a b hb _ => exact sub_nonneg.mpr (show s.val ≤ b.val from (J.upperEnd_iff b).mp hb s)

theorem forward_target {s : J} (hs : s ∈ C.source) : C.forward s.val ∈ C.target := by
  cases C with
  | middle => exact hs
  | lower a b ha _ =>
    exact ⟨sub_nonneg.mpr (show a.val ≤ s.val from (J.lowerEnd_iff a).mp ha s),
      sub_lt_sub_right (show s.val < b.val from hs) _⟩
  | upper a b hb _ =>
    exact ⟨sub_nonneg.mpr (show s.val ≤ b.val from (J.upperEnd_iff b).mp hb s),
      sub_lt_sub_left (show a.val < s.val from hs) _⟩

theorem backward_source {t : ℝ} (ht : t ∈ C.target) :
    ∃ h : C.backward t ∈ J.carrier, (⟨C.backward t,h⟩ : J) ∈ C.source := by
  cases C with
  | middle a b _ =>
    exact ⟨J.connected.out a.property b.property ⟨ht.1.le,ht.2.le⟩,ht.1,ht.2⟩
  | lower a b _ _ =>
    have h₁ : a.val ≤ t + a.val := le_add_of_nonneg_left ht.1
    have h₂ : t + a.val < b.val := lt_sub_iff_add_lt.mp ht.2
    exact ⟨J.connected.out a.property b.property ⟨h₁,h₂.le⟩,h₂⟩
  | upper a b _ _ =>
    have h₁ : a.val < b.val - t := lt_sub_comm.mp ht.2
    have h₂ : b.val - t ≤ b.val := sub_le_self _ ht.1
    exact ⟨J.connected.out a.property b.property ⟨h₁.le,h₂⟩,h₁⟩

@[simp] theorem forward_backward (t : ℝ) : C.forward (C.backward t) = t := by
  cases C <;> simp [forward,backward]

@[simp] theorem backward_forward (t : ℝ) : C.backward (C.forward t) = t := by
  cases C <;> simp [forward,backward]

theorem forward_smooth : ContDiff ℝ ∞ C.forward := by
  cases C with
  | middle => exact contDiff_id
  | lower => exact contDiff_id.sub contDiff_const
  | upper => exact contDiff_const.sub contDiff_id

theorem backward_smooth : ContDiff ℝ ∞ C.backward := by
  cases C with
  | middle => exact contDiff_id
  | lower => exact contDiff_id.add contDiff_const
  | upper => exact contDiff_const.sub contDiff_id

private def fromModel (y : C.model) : J := by
  classical
  exact if h : C.backward y.val ∈ J.carrier then ⟨C.backward y.val,h⟩ else Classical.arbitrary _

private theorem fromModel_val {y : C.model} (hy : y.val ∈ C.target) :
    (C.fromModel y).val = C.backward y.val := by
  rw [fromModel,dif_pos (C.backward_source hy).choose]

/-- A homeomorphism of an open window onto an open subset of the
appropriate model, with the given affine coordinate on the source. -/
def chart : OpenPartialHomeomorph J C.model where
  source := C.source
  target := Subtype.val ⁻¹' C.target
  toFun := fun s => ⟨C.forward s.val,C.forward_model s⟩
  invFun := C.fromModel
  map_source' := fun _ hs => C.forward_target hs
  map_target' := by
    intro y hy
    obtain ⟨h,hh⟩ := C.backward_source hy
    exact (show (⟨C.backward y.val,h⟩ : J) = C.fromModel y from
      Subtype.ext (C.fromModel_val hy).symm) ▸ hh
  left_inv' := by
    intro s hs
    exact Subtype.ext ((C.fromModel_val (y := ⟨_,C.forward_model s⟩)
      (C.forward_target hs)).trans (C.backward_forward _))
  right_inv' := by
    intro y hy
    apply Subtype.ext
    exact (congrArg C.forward (C.fromModel_val hy)).trans (C.forward_backward _)
  open_source := C.open_source
  open_target := C.open_target
  continuousOn_toFun :=
    ((C.forward_smooth.continuous.comp continuous_subtype_val).subtype_mk _).continuousOn
  continuousOn_invFun := by
    apply IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact (C.backward_smooth.continuous.comp continuous_subtype_val).continuousOn.congr
      fun _ hy => C.fromModel_val hy

@[simp] theorem chart_source : C.chart.source = C.source := rfl
@[simp] theorem chart_target : C.chart.target = Subtype.val ⁻¹' C.target := rfl
@[simp] theorem chart_val (s : J) : (C.chart s).val = C.forward s.val := rfl

theorem chart_symm_val {y : C.model} (hy : y ∈ C.chart.target) :
    (C.chart.symm y).val = C.backward y.val := C.fromModel_val hy

def transition (D : Chart J) : ℝ → ℝ := D.forward ∘ C.backward

theorem transition_smooth (D : Chart J) : ContDiff ℝ ∞ (C.transition D) :=
  D.forward_smooth.comp C.backward_smooth

theorem transition_eq (D : Chart J) {y : C.model} (hy : y ∈ C.chart.target) :
    (D.chart (C.chart.symm y)).val = C.transition D y.val :=
  congrArg D.forward (C.chart_symm_val hy)

theorem forward_deriv (t : ℝ) : HasDerivAt C.forward C.timeTangent t := by
  cases C with
  | middle => exact hasDerivAt_id t
  | lower => exact (hasDerivAt_id t).sub_const _
  | upper => exact (hasDerivAt_id t).const_sub _

theorem backward_deriv (t : ℝ) : HasDerivAt C.backward C.timeTangent t := by
  cases C with
  | middle => exact hasDerivAt_id t
  | lower => exact (hasDerivAt_id t).add_const _
  | upper => exact (hasDerivAt_id t).const_sub _

theorem tangent_real (t : ℝ) (ht : t ∈ C.target) :
    derivWithin C.backward C.target t * C.timeTangent = 1 := by
  rw [(C.backward_deriv t).hasDerivWithinAt.derivWithin (C.target_uniqueDiff t ht)]
  cases C <;> simp [timeTangent]

theorem tangent_lower {s : J} (hs : s ∈ C.source) (hl : s ∈ J.lowerEnd) :
    C.timeTangent = 1 := by
  cases C with
  | middle | lower => rfl
  | upper a _ _ _ => exact ((not_lt_of_ge ((J.lowerEnd_iff s).mp hl a)) hs).elim

theorem tangent_upper {s : J} (hs : s ∈ C.source) (hu : s ∈ J.upperEnd) :
    C.timeTangent = -1 := by
  cases C with
  | middle _ b _ => exact ((not_lt_of_ge ((J.upperEnd_iff s).mp hu b)) hs.2).elim
  | lower _ b _ _ => exact ((not_lt_of_ge ((J.upperEnd_iff s).mp hu b)) hs).elim
  | upper => rfl

end Chart
end Curvature.Time
