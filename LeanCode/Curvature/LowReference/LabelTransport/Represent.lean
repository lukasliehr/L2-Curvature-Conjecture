import Curvature.ProductSlab.RadialIntegral.Sections
import Curvature.Registration.UnitAtoms.Represent

/-!
# Representation from a scalar identity

For Lemma `st:fd180-6:transport`. Let the null lapses of the phases of a unit slab have a common
bound. For every coefficient with finite integrated norm the integrand of the wave identity is
Bochner integrable in `L²` of every compact set, its Bochner integral does not depend on the joint
radial version, and it is almost everywhere the absolutely convergent scalar integral. So a scalar
identity for one version gives the representation with every version, for the integral over the
product and for the iterated integral over the angle and then the label.
-/

open Filter MeasureTheory Module Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.LabelTransport

open Angular (Sphere σ)
open Cartan (Plancherel.Joint)
open Fourier.ProductL2 (slice)
open Registration (UnitCoefficient UnitPhase UnitSlab UnitSources)

local notation "A₄" => 𝓡∂ 4
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)

universe u

variable {terminal : Bool} {S : UnitSlab.{u} terminal} {n : ℕ} {ph : Fin n → UnitPhase S}
    {G : UnitSources ph}

/-- The same coefficient with another joint radial version -/
def withProfile (Q : UnitCoefficient G) (P : Plancherel.Joint Q.c) : UnitCoefficient G :=
  { Q with profile := P }

/-- The integrand is jointly measurable in the label, the angle and the point. -/
theorem field_measurable (Q : UnitCoefficient G) (a : Slot) :
    Measurable (Function.uncurry (Q.field a)) := by
  have hu : Measurable fun z : (G.Γ × Sphere) × S.M => (G.phase z.1.1).u z.1.2 z.2 :=
    G.choose_measurable (fun i => Function.uncurry (ph i).u)
      fun i => (ph i).smooth.continuous.measurable
  have hd : Measurable fun z : (G.Γ × Sphere) × S.M =>
      Connection.D A₄ (S.C.e a) ((G.phase z.1.1).u z.1.2) z.2 :=
    G.choose_measurable (fun j z => Connection.D A₄ (S.C.e a) ((ph j).u z.1) z.2) fun j =>
      (Coarea.scalar_contMDiff ((ph j).frame_derivative a)).continuous.measurable
  exact (((Complex.measurable_ofReal.comp hd).const_mul Complex.I).mul
    (Q.profile.measurable.comp (measurable_fst.prodMk hu))).indicator G.masks.1

variable {C₀ : ℝ} (hc : 1 ≤ C₀) (hb : ∀ i θ p, (ph i).b θ p ∈ Icc C₀⁻¹ C₀) (Q : UnitCoefficient G)
    (a : Slot) {K : Set S.M} (hK : IsCompact K)
include hc hb hK

/-- The sections of the integrand lie in `L²` of every compact set. -/
theorem field_mem : ∀ᵐ z ∂G.ν.prod σ, MemLp (Q.field a z) 2 (S.dV.restrict K) := by
  filter_upwards [(G.family hc hb).ae_field b₄ a Q.profile hK] with z hz
  exact hz.1.ae_eq (ae_restrict_of_ae (Q.ae_field hc hb a z))

theorem classes_ae :
    (G.family hc hb).classes b₄ a Q.profile K =ᵐ[G.ν.prod σ] Q.classes a K := by
  filter_upwards [(G.family hc hb).ae_field b₄ a Q.profile hK,field_mem hc hb Q a hK] with z hz hz'
  have he : ⇑(Q.classes a K z) =ᵐ[S.dV.restrict K] Q.field a z :=
    Fourier.ProductL2.coe_slice (f := Function.uncurry (Q.field a)) (x := z) hz'
  exact Lp.ext ((hz.2.trans (ae_restrict_of_ae (Q.ae_field hc hb a z))).trans he.symm)

/-- Bochner integrability in complex bulk `L²` over the product of the labels and the angles. -/
theorem classes_integrable : Integrable (Q.classes a K) (G.ν.prod σ) :=
  ((G.family hc hb).integrable b₄ a Q.profile hK).congr (classes_ae hc hb Q a hK)

/-- The Bochner integral does not depend on the joint radial version. -/
theorem integral_version (P : Plancherel.Joint Q.c) :
    ∫ z, (withProfile Q P).classes a K z ∂G.ν.prod σ = ∫ z, Q.classes a K z ∂G.ν.prod σ := by
  refine integral_congr_ae ?_
  filter_upwards [classes_ae hc hb (withProfile Q P) a hK,classes_ae hc hb Q a hK,
    (G.family hc hb).classes_congr b₄ a P hK Q.profile] with z h₁ h₂ h₃
  exact h₁.symm.trans (h₃.trans h₂)

/-- The Bochner integral is almost everywhere the absolutely convergent scalar integral. -/
theorem integral_scalar :
    (∀ᵐ p ∂S.dV.restrict K, Integrable (fun z => Q.field a z p) (G.ν.prod σ)) ∧
    ⇑(∫ z, Q.classes a K z ∂G.ν.prod σ) =ᵐ[S.dV.restrict K]
      fun p => ∫ z, Q.field a z p ∂G.ν.prod σ := by
  letI : SigmaFinite S.dV := (S.cartan.sigma_finite b₄).1
  letI := G.sigma
  letI := (Fourier.separable_square_classes (S.dV.restrict K) ℝ).1
  have hm := (field_measurable Q a).aestronglyMeasurable
    (μ := (G.ν.prod σ).prod (S.dV.restrict K))
  have hf : ∫⁻ z, eLpNorm (fun p => Function.uncurry (Q.field a) (z,p)) 2 (S.dV.restrict K)
      ∂G.ν.prod σ < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (classes_integrable hc hb Q a hK).2
    filter_upwards [field_mem hc hb Q a hK] with z hz
    exact (eLpNorm_congr_ae (Fourier.ProductL2.coe_slice
      (f := Function.uncurry (Q.field a)) (x := z) hz)).symm.trans (Lp.enorm_def _).symm
  have H := ProductSlab.FixedPhase.integral_slices hm hf
  exact ⟨H.2.2.1,H.2.2.2.1⟩

omit hK

/-- A scalar identity for one joint version gives the representation for every version, as an
iterated integral and as an integral over the product. -/
theorem represents_of_scalar (P : Plancherel.Joint Q.c) {φ : S.M → ℝ} (hφ : SmoothScalar A₄ φ)
    (h : ∀ a, ∀ᵐ p ∂S.dV, Connection.D A₄ (S.C.e a) φ p =
      (∫ z, (withProfile Q P).field a z p ∂G.ν.prod σ).re) :
    Q.Represents φ ∧ ∀ (a : Slot) (K : Set S.M), IsCompact K →
      Connection.D A₄ (S.C.e a) φ =ᵐ[S.dV.restrict K] ⇑(Complex.reCLM.compLpL 2 (S.dV.restrict K)
        (∫ z, Q.classes a K z ∂G.ν.prod σ)) := by
  letI := G.sigma
  have key (a : Slot) (K : Set S.M) (hK : IsCompact K) :
      Connection.D A₄ (S.C.e a) φ =ᵐ[S.dV.restrict K]
        ⇑(Complex.reCLM.compLpL 2 (S.dV.restrict K) (∫ z, Q.classes a K z ∂G.ν.prod σ)) := by
    have h₁ := (integral_scalar hc hb (withProfile Q P) a hK).2
    rw [integral_version hc hb Q a hK P] at h₁
    filter_upwards [ae_restrict_of_ae (h a),h₁,Complex.reCLM.coeFn_compLpL
      (∫ z, Q.classes a K z ∂G.ν.prod σ)] with p hp hp₁ hp₂
    rw [hp,hp₂,hp₁]
    rfl
  refine ⟨⟨hφ,fun a K hK => field_mem hc hb Q a hK,fun a K hK => classes_integrable hc hb Q a hK,
    fun a K hK => ?_⟩,key⟩
  rw [UnitCoefficient.realPart,(MaskBackground.bochner (classes_integrable hc hb Q a hK)).2.2]
  exact key a K hK

end Curvature.LowReference.LabelTransport
