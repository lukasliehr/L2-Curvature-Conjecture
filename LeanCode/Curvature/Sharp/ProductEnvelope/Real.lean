import Curvature.Sharp.ProductEnvelope.Complex
import Curvature.Sharp.PlaneAction

/-!
# Real scalar products in the same Fourier normalization

Take the singleton orthonormal basis of the real line. Its unique
complex coordinate is the usual inclusion of real scalar functions,
and commutes with the L¹ and L² Fourier realizations.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.ProductEnvelope
open Sobolev (L2Class Hs Complexified embedL2)
open Sobolev.Complexified (embed)

abbrev RealPlane := L2Class 2 ℝ
abbrev RealH (s : ℝ) := Hs.realSpace s 2 ℝ
abbrev basis := complexBasis (OrthonormalBasis.singleton Unit ℝ)

theorem basis_embed (v : ℝ) : basis.repr (embed v) () = (v : ℂ) := by
  rw [basis,complexBasis_repr,OrthonormalBasis.singleton_repr]

theorem basis_norm (v : Complexified ℝ) : ‖basis.repr v ()‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he := PiLp.norm_sq_eq_of_L2 _ (basis.repr v)
  simpa only [basis.repr.norm_map,Fintype.sum_unique] using he.symm

def complex (v : RealPlane) : Plane := coordinateLp basis () (embedL2 v)

theorem complex_ae (v : RealPlane) :
    ⇑(complex v) =ᵐ[volume] fun x => (v x : ℂ) := by
  filter_upwards [coordinateLp_apply basis () (embedL2 v),Sobolev.embedL2_ae v] with x hx he
  rw [complex,hx,he,basis_embed]

theorem complex_enorm (v : RealPlane) : ‖complex v‖ₑ = ‖v‖ₑ := by
  rw [Lp.enorm_def,Lp.enorm_def,eLpNorm_congr_ae (complex_ae v)]
  exact eLpNorm_congr_norm_ae (.of_forall fun _ => Complex.norm_real _)

variable {s : ℝ}
def scalar (v : RealH s) := coordinateH basis () s v.val

theorem scalar_size (r : ℝ) (v : RealH s) :
    hSize r (scalar v).frequency = hSize r v.val.frequency := by
  rw [scalar,hSize_congr r (coordinateH_frequency basis () _)]
  refine eLpNorm_congr_norm_ae (.of_forall fun _ => ?_)
  rw [norm_smul,norm_smul,basis_norm]

theorem scalar_enorm (v : RealH s) : ‖scalar v‖ₑ = ‖v‖ₑ := by
  rw [← hSize_frequency,scalar_size,hSize_frequency]
  rfl

theorem scalar_physical (hs : 0 ≤ s) (v : RealH s) :
    Hs.physical hs (scalar v) = complex (Hs.realPhysical hs v) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (Hs.physical hs (scalar v)) = 𝓕 (complex (Hs.realPhysical hs v))
  rw [complex,Hs.embedL2_realPhysical,coordinate_fourier]
  exact Lp.ext ((Hs.fourier_physical hs _).trans ((coordinateH_frequency basis () v.val).trans
    (((Hs.fourier_physical hs v.val).symm.fun_comp (coord basis ())).trans
      (coordinateLp_apply basis () _).symm)))

theorem complex_localized {N j : ℕ} {u : RealPlane} (hu : RealLocalized N j u) :
    Localized N j (complex u) := by
  unfold Localized complex
  rw [coordinate_fourier]
  filter_upwards [coordinateLp_apply basis () (𝓕 (embedL2 u)),hu] with ξ hξ he
  intro hn
  rw [hξ,he hn,map_zero,PiLp.zero_apply]

theorem block_scalar (C : Cutoff) (j : ℕ) (v : RealH s) :
    block C j (scalar v) = complex (realBlock C j v) := by
  rw [complex,embed_realBlock]
  exact ((p_symbol C s j).coordinate basis () v.val).symm

theorem project_complex (C : Cutoff) (j : ℕ) (v : RealPlane) :
    project C j (complex v) = complex (realProject C j v) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 (project C j (complex v)) = 𝓕 (complex (realProject C j v))
  rw [complex,complex,embed_realProject,coordinate_fourier]
  refine Lp.ext ((project_fourier C j _).trans (EventuallyEq.trans ?_
    (coordinateLp_apply basis () _).symm))
  rw [coordinate_fourier]
  filter_upwards [coordinateLp_apply basis () (𝓕 (embedL2 v)),
    project_fourier C j (embedL2 v)] with ξ hξ hp
  rw [hξ,hp,← Complex.coe_smul,← Complex.coe_smul,map_smul,PiLp.smul_apply]

def rmultiply : RealPlane →L[ℝ] RealPlane →L[ℝ] L1Class ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume 2 2 1

theorem rmultiply_ae (v w : RealPlane) :
    ⇑(rmultiply v w) =ᵐ[volume] fun x => v x * w x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) v w

theorem scalar_l1 (v w : RealPlane) :
    scalar (realL1 ℝ (rmultiply v w)) = l1 ℂ (multiply (complex v) (complex w)) := by
  let f := embedL1 (rmultiply v w)
  let g := multiply (complex v) (complex w)
  have he (ξ : X) : coord basis () (𝓕 (f : X → Complexified ℝ) ξ) =
      𝓕 (g : X → ℂ) ξ := by
    rw [Sobolev.fourier_integral,Sobolev.fourier_integral,
      ← (coord basis ()).integral_comp_comm (Sobolev.integrable_kernel_smul
        (L1.integrable_coeFn f) _ _)]
    refine integral_congr_ae ?_
    filter_upwards [embedL1_ae (rmultiply v w),rmultiply_ae v w,multiply_ae (complex v) (complex w),
      complex_ae v,complex_ae w] with x hf hr hg hv hw
    rw [map_smul]
    change _ • basis.repr (embedL1 (rmultiply v w) x) () = _ • multiply (complex v) (complex w) x
    rw [hf,basis_embed,hr,hg,hv,hw,Complex.ofReal_mul]
  apply Hs.frequency_ext
  exact (coordinateH_frequency basis () _).trans (((frequency_l1 f).fun_comp (coord basis ())).trans
    ((EventuallyEq.of_eq (funext he)).trans (frequency_l1 g).symm))

theorem real_realize {r : ℝ} (hr : 0 ≤ r) (u : L1Class ℝ)
    (hu : hSize r (realL1 ℝ u).val.frequency < ⊤) :
    ∃ z : RealH r, ⇑(Hs.realPhysical hr z) =ᵐ[volume] u ∧
      ‖z‖ₑ = hSize r (realL1 ℝ u).val.frequency := by
  obtain ⟨z,hz,he⟩ := realize hr (embedL1 u) hu
  have hz' := hz.trans (embedL1_ae u)
  have h : z ∈ Hs.realSpace r 2 ℝ :=
    (Hs.mem_realSpace_iff_physical hr z).mpr (hz'.mono fun x hx => ⟨u x,hx.symm⟩)
  refine ⟨⟨z,h⟩,?_,he⟩
  filter_upwards [Hs.realPhysical_embed hr ⟨z,h⟩,hz'] with x hx hx'
  exact embed.injective (hx.trans hx')

end Curvature.Sharp.ProductEnvelope
