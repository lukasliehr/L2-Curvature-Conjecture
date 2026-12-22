import Curvature.Heat.FormInterpolation
import Curvature.Heat.Scale.Operators.Dilation

/-!
# The extended norm on the range of the fourth root

For `st:short-null:setting` (3), the half norm of a closed form is the
norm of the preimage under the fourth root of its resolvent and is
infinite off the range. Its square is the quadratic interpolation norm
up to the normalizing constant, for every vector of the pivot space.
A unitary equivalence of two forms carries the resolvent, all its real
symbols and the half norm to each other.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat Curvature.Interpolation
attribute [local instance] InnerProductSpace.complexToReal

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The preimage norm on the range of the fourth root, infinite elsewhere. -/
def rangeSize (F : ClosedForm H V) (x : H) : ℝ≥0∞ :=
  ⨅ (y : H) (_ : F.quarter y = x), ‖y‖ₑ

/-- The same quantity formed inside the real fixed space. -/
def realRangeSize {F : ClosedForm H V} (A : F.Conjugation) (x : A.ambient.fixed) : ℝ≥0∞ :=
  ⨅ (y : A.ambient.fixed) (_ : A.fixedQuarter y = x), ‖y‖ₑ

section Range
variable (F : ClosedForm H V)

theorem rangeSize_apply (y : H) : rangeSize F (F.quarter y) = ‖y‖ₑ := by
  refine le_antisymm (iInf₂_le (f := fun z (_ : F.quarter z = F.quarter y) => ‖z‖ₑ) y rfl)
    (le_iInf₂ fun z hz => ?_)
  rw [F.quarter_injective hz]

theorem rangeSize_outside {x : H} (hx : x ∉ F.quarter.range) : rangeSize F x = ⊤ :=
  iInf₂_eq_top.mpr fun y hy => (hx ⟨y,hy⟩).elim

theorem rangeSize_finite {x : H} : rangeSize F x < ⊤ ↔ ∃ y, F.quarter y = x := by
  constructor
  · intro h
    by_contra hx
    exact h.ne (rangeSize_outside F fun ⟨y,hy⟩ => hx ⟨y,hy⟩)
  · rintro ⟨y,rfl⟩
    rw [rangeSize_apply]
    exact enorm_lt_top

private theorem scale_ne : ENNReal.ofReal (c (1/2)) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (c_pos (by norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1))).ne'

/-- The interpolation norm for every vector, including those of infinite norm. -/
theorem pair_size (x : H) :
    F.pair.size (1/2) x ^ 2 = ENNReal.ofReal (c (1/2)) * rangeSize F x ^ 2 := by
  by_cases hx : x ∈ F.quarter.range
  · obtain ⟨y,rfl⟩ := hx
    rw [show rangeSize F (F.quarter.toLinearMap y) = ‖y‖ₑ from rangeSize_apply F y]
    exact F.interpolation_size y
  · rw [F.interpolation_infinite hx,rangeSize_outside F hx,ENNReal.top_pow two_ne_zero,
      ENNReal.mul_top scale_ne]

/-- The normalizing constant cancels in any comparison of interpolation norms. -/
theorem cancel {S T a b m : ℝ≥0∞} (hS : S ^ 2 = ENNReal.ofReal (c (1/2)) * a ^ 2)
    (hT : T ^ 2 = ENNReal.ofReal (c (1/2)) * b ^ 2) (h : S ≤ m * T) : a ≤ m * b := by
  have hs := pow_le_pow_left₀ zero_le h 2
  rw [mul_pow,hS,hT,mul_left_comm,ENNReal.mul_le_mul_iff_right scale_ne ENNReal.ofReal_ne_top,
    ← mul_pow] at hs
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp hs

end Range

section Real
variable {F : ClosedForm H V} (A : F.Conjugation)

theorem realRangeSize_apply (y : A.ambient.fixed) :
    realRangeSize A (A.fixedQuarter y) = ‖y‖ₑ := by
  refine le_antisymm (iInf₂_le
    (f := fun z (_ : A.fixedQuarter z = A.fixedQuarter y) => ‖z‖ₑ) y rfl)
    (le_iInf₂ fun z hz => ?_)
  rw [A.fixedQuarter_injective hz]

/-- The real construction is the restriction of the complex one. -/
theorem realRangeSize_eq (x : A.ambient.fixed) : realRangeSize A x = rangeSize F x := by
  by_cases hx : x ∈ A.fixedQuarter.range
  · obtain ⟨y,rfl⟩ := hx
    exact (realRangeSize_apply A y).trans (rangeSize_apply F y).symm
  · rw [rangeSize_outside F (mt (A.fixedQuarter_range x).mpr hx)]
    exact iInf₂_eq_top.mpr fun y hy => (hx ⟨y,hy⟩).elim

theorem real_pair_size (x : A.ambient.fixed) :
    A.pair.size (1/2) x ^ 2 = ENNReal.ofReal (c (1/2)) * realRangeSize A x ^ 2 := by
  rw [A.interpolation_size_eq,pair_size,realRangeSize_eq]

end Real

section Map
variable {H' V' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']

/-- Bounds at the two endpoints on all decompositions of a vector bound the half norm. -/
theorem rangeSize_le {F : ClosedForm H V} {F' : ClosedForm H' V'} {a b : ℝ} {x : H} {y : H'}
    (ha : 0 ≤ a) (h : Pair.Transfers F.pair F'.pair a b x y) :
    rangeSize F' y ≤ ENNReal.ofReal (max a b) * rangeSize F x :=
  cancel (pair_size F' y) (pair_size F x) (h.size_max (F.mem_pair x) ha _)

/-- Isometric identifications of pivot space and form domain compatible with the inclusions. -/
structure FormIso (F : ClosedForm H V) (F' : ClosedForm H' V') where
  pivot : H ≃ₗᵢ[ℂ] H'
  domain : V ≃ₗᵢ[ℂ] V'
  commutes : ∀ v, pivot (F.iota v) = F'.iota (domain v)

namespace FormIso
variable {F : ClosedForm H V} {F' : ClosedForm H' V'} (U : FormIso F F')

/-- The energy itself is preserved, not only its completion norm. -/
theorem energy (u v : V) : F'.q (U.domain u) (U.domain v) = F.q u v := by
  rw [ClosedForm.q,ClosedForm.q,← U.commutes,← U.commutes,U.domain.inner_map_map,
    U.pivot.inner_map_map]

theorem resolventV (x : H) : U.domain (F.resolventV x) = F'.resolventV (U.pivot x) := by
  apply ext_inner_left ℂ
  intro w
  obtain ⟨v,rfl⟩ := U.domain.surjective w
  rw [U.domain.inner_map_map,F.inner_resolventV,F'.inner_resolventV,← U.commutes,
    U.pivot.inner_map_map]

/-- Variational uniqueness identifies the resolvents. -/
theorem resolvent (x : H) : U.pivot (F.resolvent x) = F'.resolvent (U.pivot x) := by
  rw [F.resolvent_apply,U.commutes,U.resolventV,F'.resolvent_apply]

theorem op (g : Symbol) : ∀ x : H, U.pivot (F.op g x) = F'.op g (U.pivot x) := by
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro x
    have hc : ContinuousMap.const Y r = r • (1 : Symbol) := by ext; simp
    rw [hc,map_smul,map_one,map_smul,map_one]
    exact U.pivot.toLinearIsometry.toContinuousLinearMap.map_smul_of_tower r x
  | id =>
    change ∀ x, U.pivot (F.op coord x) = F'.op coord (U.pivot x)
    rw [F.op_coord,F'.op_coord]
    exact U.resolvent
  | star_id =>
    have he : star coord = coord := by ext; simp
    change ∀ x, U.pivot (F.op (star coord) x) = F'.op (star coord) (U.pivot x)
    rw [he,F.op_coord,F'.op_coord]
    exact U.resolvent
  | add g h hg hh =>
    intro x
    rw [map_add,map_add,add_apply,add_apply,map_add,hg,hh]
  | mul g h hg hh =>
    intro x
    rw [map_mul,map_mul]
    change U.pivot (F.op g (F.op h x)) = F'.op g (F'.op h (U.pivot x))
    rw [hg,hh]
  | frequently g hg =>
    intro x
    have h₁ : Continuous fun f : Symbol => U.pivot (F.op f x) :=
      U.pivot.continuous.comp (F.op_continuous.clm_apply continuous_const)
    have h₂ : Continuous fun f : Symbol => F'.op f (U.pivot x) :=
      F'.op_continuous.clm_apply continuous_const
    exact (isClosed_eq h₁ h₂).mem_of_frequently_of_tendsto (hg.mono fun _ hy => hy x) tendsto_id

theorem quarter (x : H) : U.pivot (F.quarter x) = F'.quarter (U.pivot x) := U.op _ x

theorem rangeSize (x : H) : ShortNull.rangeSize F' (U.pivot x) = ShortNull.rangeSize F x := by
  by_cases hx : x ∈ F.quarter.range
  · obtain ⟨y,hy⟩ := hx
    change F.quarter y = x at hy
    rw [← hy,U.quarter,rangeSize_apply,rangeSize_apply,U.pivot.enorm_map]
  · rw [rangeSize_outside F hx,rangeSize_outside F']
    rintro ⟨y,hy⟩
    refine hx ⟨U.pivot.symm y,U.pivot.injective ?_⟩
    change U.pivot (F.quarter (U.pivot.symm y)) = U.pivot x
    rw [U.quarter,U.pivot.apply_symm_apply]
    exact hy

/-- The interpolation norm agrees in the two realizations. -/
theorem pair_size (x : H) : F'.pair.size (1/2) (U.pivot x) = F.pair.size (1/2) x := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [ShortNull.pair_size,ShortNull.pair_size,U.rangeSize]

def symm : FormIso F' F where
  pivot := U.pivot.symm
  domain := U.domain.symm
  commutes v := U.pivot.injective <| by
    rw [U.pivot.apply_symm_apply,U.commutes,U.domain.apply_symm_apply]

def trans {H'' V'' : Type*} [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
    [CompleteSpace H''] [NormedAddCommGroup V''] [InnerProductSpace ℂ V''] [CompleteSpace V'']
    {F'' : ClosedForm H'' V''} (W : FormIso F' F'') : FormIso F F'' where
  pivot := U.pivot.trans W.pivot
  domain := U.domain.trans W.domain
  commutes v := by
    rw [LinearIsometryEquiv.trans_apply,U.commutes,W.commutes,LinearIsometryEquiv.trans_apply]

end FormIso

variable (F : ClosedForm H V) (U : H ≃ₗᵢ[ℂ] H')

/-- The same form domain included in a unitarily equivalent pivot space. -/
def changePivot : ClosedForm H' V where
  iota := U.toLinearIsometry.toContinuousLinearMap.comp F.iota
  injective := U.injective.comp F.injective
  dense := U.surjective.denseRange.comp F.dense U.continuous
  norm_le v := (U.norm_map _).trans_le (F.norm_le v)

theorem changePivot_iota (v : V) : (changePivot F U).iota v = U (F.iota v) := rfl

theorem changePivot_q : (changePivot F U).q = F.q := by
  funext u v
  rw [ClosedForm.q,ClosedForm.q,changePivot_iota,changePivot_iota,U.inner_map_map]

def pivotIso : FormIso F (changePivot F U) := ⟨U,.refl ℂ V,fun _ => rfl⟩

end Map
end Curvature.Optical.ShortNull
