import Curvature.Initial.Inversion.Annulus
import Curvature.Initial.Coercivity.Setting.Fourier
import Curvature.FIO.Coupled

/-!
# Frequency balls and the absolute derivative

Definition 66.1(1), `st:initial-bounds:setting`. The inputs may now have
frequency support containing zero. Use the same Hilbert classes,
punctured tests, ordered signs and unitary transform as at the inverse.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.Bounds
open FIO (Scalar frequency)
open FIO (X)

def D : Submodule ℂ Scalar where
  carrier := {h | ∃ R : ℝ, 0 < R ∧ ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0}
  zero_mem' := ⟨1,one_pos,(Lp.coeFn_zero ℂ 2 volume).mono fun _ he _ => he⟩
  add_mem' := by
    rintro u v ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
    refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hu,hv,Lp.coeFn_add u v] with ξ h₁ h₂ he hx
    rw [he,Pi.add_apply,h₁ ((le_max_left _ _).trans_lt hx),h₂ ((le_max_right _ _).trans_lt hx),
      zero_add]
  smul_mem' := by
    rintro c u ⟨a,ha,hu⟩
    refine ⟨a,ha,?_⟩
    filter_upwards [hu,Lp.coeFn_smul c u] with ξ h he hx
    rw [he,Pi.smul_apply,h hx,smul_zero]

theorem annular_le : Inversion.Dstar ≤ D := by
  intro h hh
  let k : Inversion.Dstar := ⟨h,hh⟩
  exact ⟨_,(Inversion.band k).upper_pos,Inversion.bounded k⟩

def annular : Inversion.Dstar →ₗ[ℂ] D := Submodule.inclusion annular_le

def tests : Inversion.S₀ →ₗ[ℂ] D := annular.comp Inversion.S₀.inclusion

theorem tests_injective : Function.Injective tests :=
  (Submodule.inclusion_injective annular_le).comp Inversion.S₀.injective

theorem integrable (h : D) : Integrable h.val volume := by
  obtain ⟨R,_,hR⟩ := h.property
  let B := closedBall (0:X) R
  letI : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hh : IntegrableOn h.val B volume := ((Lp.memLp h.val).restrict B).integrable (by norm_num)
  refine (hh.integrable_indicator measurableSet_closedBall).congr ?_
  filter_upwards [hR] with ξ he
  by_cases hx : ξ ∈ B
  · exact indicator_of_mem hx _
  · exact (indicator_of_notMem hx _).trans
      (he (lt_of_not_ge (fun hh => hx (mem_closedBall_zero_iff.mpr hh)))).symm

def low (R : ℝ) (h : Scalar) : Scalar :=
  ((Lp.memLp h).indicator (measurableSet_closedBall (x := (0:X)) (ε := R))).toLp _

theorem low_ae (R : ℝ) (h : Scalar) :
    ⇑(low R h) =ᵐ[volume] (closedBall 0 R).indicator (⇑h) :=
  ((Lp.memLp h).indicator (measurableSet_closedBall (x := (0:X)) (ε := R))).coeFn_toLp

theorem low_mem {R : ℝ} (hR : 0 < R) (h : Scalar) : low R h ∈ D := by
  refine ⟨R,hR,?_⟩
  filter_upwards [low_ae R h] with ξ he hx
  exact he.trans (indicator_of_notMem (fun hz => hx.not_ge (mem_closedBall_zero_iff.mp hz)) _)

def high (R : ℝ) (h : Scalar) : Scalar := h - low R h

def radial (f : Scalar) (ξ : X) := ‖ξ‖ • f ξ

theorem radial_add (f h : Scalar) :
    radial (f+h) =ᵐ[volume] radial f + radial h := by
  filter_upwards [Lp.coeFn_add f h] with ξ he
  rw [Pi.add_apply,radial,he,Pi.add_apply,smul_add]
  rfl

theorem radial_smul (c : ℂ) (h : Scalar) :
    radial (c • h) =ᵐ[volume] c • radial h := by
  filter_upwards [Lp.coeFn_smul c h] with ξ he
  rw [Pi.smul_apply,radial,he,Pi.smul_apply,smul_comm]
  rfl

def radiusDomain : Submodule ℂ Scalar where
  carrier := {h | MemLp (radial h) 2 volume}
  zero_mem' := MemLp.zero.ae_eq (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure X)] with ξ he
    rw [radial,he,Pi.zero_apply,smul_zero])
  add_mem' := fun {f h} hf hh => (MemLp.add hf hh).ae_eq (radial_add f h).symm
  smul_mem' := fun c h hh => (MemLp.const_smul hh c).ae_eq (radial_smul c h).symm

theorem mem_radial (h : radiusDomain) : MemLp (radial h.val) 2 volume := h.property

def radius : radiusDomain →ₗ[ℂ] Scalar where
  toFun h := (mem_radial h).toLp _
  map_add' f h := Lp.ext <| (mem_radial (f+h)).coeFn_toLp.trans <|
    (radial_add f.val h.val).trans <|
      (((mem_radial f).coeFn_toLp.add (mem_radial h).coeFn_toLp).symm.trans
        (Lp.coeFn_add _ _).symm)
  map_smul' c h := Lp.ext <| (mem_radial (c • h)).coeFn_toLp.trans <|
    (radial_smul c h.val).trans <|
      (((mem_radial h).coeFn_toLp.const_smul c).symm.trans (Lp.coeFn_smul _ _).symm)

theorem radius_ae (h : radiusDomain) :
    ⇑(radius h) =ᵐ[volume] fun ξ => ‖ξ‖ • h.val ξ := (mem_radial h).coeFn_toLp

def absoluteDomain := radiusDomain.comap frequency.toLinearEquiv.toLinearMap

def absolute : absoluteDomain →ₗ[ℂ] Scalar :=
  frequency.symm.toLinearEquiv.toLinearMap.comp (radius.comp
    (frequency.toLinearEquiv.toLinearMap.restrict (p := absoluteDomain) (q := radiusDomain)
      fun _ hh => hh))

theorem absolute_ae (h : absoluteDomain) :
    ⇑(frequency (absolute h)) =ᵐ[volume] fun ξ => ‖ξ‖ • frequency h.val ξ := by
  change ⇑(frequency (frequency.symm (radius ⟨frequency h.val,h.property⟩))) =ᵐ[volume] _
  rw [frequency.apply_symm_apply]
  exact radius_ae _

end Curvature.Initial.Bounds
