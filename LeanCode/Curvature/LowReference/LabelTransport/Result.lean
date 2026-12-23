import Curvature.LowReference.LabelTransport.Pointwise
import Curvature.LowReference.LabelTransport.Represent
import Curvature.LowReference.LabelTransport.SlopeBound
import Curvature.LowReference.LabelTransport.Versions

/-!
# Transport of the wave identity to the unit labels

Lemma `st:fd180-6:transport`. On a normalized product let `V = (d^W B_l)^α_β` be a mixed entry and
let a strongly measurable family `f_γ ∈ 𝒲` over `Γ = {±1} ⊔ ({±1} × [0,1])` of finite integrated
norm give the complex differentiated wave identity of V for the four directions, with absolutely
convergent scalar integrals. For both clocks `q = ±1` the family `f^q_γ = δ 𝒞_κ f_γ`, with
`κ = qσ_γ` and `δ = s_α s_β`, has joint spectral and radial representatives such that:

* the section classes are strongly measurable, have the norms of `f_γ` and the same integrated norm;
* the radial representative is the ordinary positive-kernel integral at every label and angle with
  radial input in `L¹ ∩ L²`;
* in `L²` of every compact subset of the export, and for the four directions, the real part of the
  Bochner integral over `Γ × S²` of `1_{q(τ-r_γ) ≥ 0} i (e_μ^q v^q)(𝒫f^q_γ)(ω,v^q)` is `e_μ^q V^q`,
  and the integral may be taken first over the angle and then over the label.

The representatives are chosen before the direction and the compact set. The phases of the product
have a chart comparison, so the null lapses of the export have a common bound on the whole slab.
The representation theorem for phase families then gives the Bochner integrability and the
independence of the radial version without coordinates. The identity itself is pointwise: the
integrand of the export is `δ s_μ 𝒞_κ` of the integrand of the product, and `Re 𝒞_κ z = Re z`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology ComplexConjugate
noncomputable section

namespace Curvature.LowReference.LabelTransport

open Angular (Space Sphere σ)
open Atoms.Radial (W product transform)
open Cartan (Plancherel.Joint)
open Export (frameSign frameSign_square)
open Initial.Annulus (Parameters)
open Registration (UnitCoefficient UnitSlab)
open Registration.Prefix (Labels.Γ Labels.measurable_sign Labels.sign Labels.sources Labels.ν)
open Registration.UnitTime (sign)
open Selected (BufferNumbers SelectedProduct)
open Terminal (InputChoices PreparedInput)

local notation "A₄" => 𝓡∂ 4

universe u

/-! ### The exported family -/

section Family

variable (b : Bool) (α β : Fin 4) {f : Labels.Γ → W}

/-- The sign `δ = s_α s_β` -/
def entrySign : ℝ := frameSign b α * frameSign b β

theorem entrySign_square : entrySign b α β * entrySign b α β = 1 := by
  rw [entrySign,mul_mul_mul_comm,frameSign_square,frameSign_square,one_mul]

theorem entrySign_norm : ‖(entrySign b α β : ℂ)‖ = 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  rcases mul_self_eq_one_iff.mp (entrySign_square b α β) with h | h <;> rw [h] <;> simp

/-- The family `f^q_γ = δ 𝒞_κ f_γ` with `κ = qσ_γ` in the weighted space 𝒲 -/
def exportedClass (f : Labels.Γ → W) (γ : Labels.Γ) : W :=
  (entrySign b α β : ℂ) • conjugateClass (sign b * Labels.sign γ) (f γ)

theorem exportedClass_norm (γ : Labels.Γ) : ‖exportedClass b α β f γ‖ = ‖f γ‖ := by
  rw [exportedClass,norm_smul,entrySign_norm,one_mul,conjugateClass_norm]

theorem exportedClass_strong (hf : StronglyMeasurable f) :
    StronglyMeasurable (exportedClass b α β f) :=
  (conjugateClass_strong (κ := fun γ => sign b * Labels.sign γ)
    (Labels.measurable_sign.const_mul (sign b)) hf).const_smul (entrySign b α β : ℂ)

theorem exportedClass_rep {F : Labels.Γ × Space → ℂ} {γ : Labels.Γ}
    (h : (f γ).rep =ᵐ[volume] fun ξ => F (γ,ξ)) :
    ⇑(exportedClass b α β f γ).stored =ᵐ[volume] W.weight fun ξ =>
      (entrySign b α β : ℂ) * conjugate (sign b * Labels.sign γ) (F (γ,ξ)) := by
  have h₁ := ((conjugateClass (sign b * Labels.sign γ) (f γ)).rep_iff _).mp
    (conjugateClass_rep (sign b * Labels.sign γ) (f γ) h)
  filter_upwards [Lp.coeFn_smul (entrySign b α β : ℂ)
    (conjugateClass (sign b * Labels.sign γ) (f γ)).stored,h₁] with ξ h₂ h₃
  refine h₂.trans ?_
  rw [Pi.smul_apply,h₃,W.weight,W.weight,smul_eq_mul,Complex.real_smul,Complex.real_smul]
  exact mul_left_comm _ _ _

/-- The coefficients of the export: the weighted section classes of `f^q_γ` -/
def exportedCoefficients (hf : StronglyMeasurable f) (hn : ∫⁻ γ, ‖f γ‖ₑ ∂Labels.ν < ⊤) :
    Cartan.Coefficients Labels.ν where
  z γ := (exportedClass b α β f γ).stored
  measurable := (W.store.continuous.comp_stronglyMeasurable
    (exportedClass_strong b α β hf)).aestronglyMeasurable
  finite := lt_of_eq_of_lt (lintegral_congr fun γ =>
    enorm_eq_iff_norm_eq.mpr (exportedClass_norm b α β γ)) hn

end Family

section Product

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p} {N : BufferNumbers} {D : PreparedInput P} (R : SelectedProduct.{u} N D 1)
    (b : Bool)

/-- The real part of the scalar integral of the export is `δ s_μ` times the one of the product. -/
theorem field_integral (Q : UnitCoefficient (Labels.sources (R.exportedPhases b)))
    {G : Labels.Γ × (Sphere × ℝ) → ℂ} {δ : ℝ}
    (h : ∀ γ θ v, Q.profile.fibre (γ,θ) v = δ * conjugate (sign b * Labels.sign γ)
      (G (γ,(θ,sign b * Labels.sign γ * v)))) (μ : Fin 4) (q : R.M)
    (hi : Integrable (branch R G μ q) (Labels.ν.prod σ)) :
    (∫ z, Q.field μ z q ∂Labels.ν.prod σ).re =
      δ * frameSign b μ * (∫ z, branch R G μ q z ∂Labels.ν.prod σ).re := by
  have hκ : Measurable fun z : Labels.Γ × Sphere => sign b * Labels.sign z.1 :=
    (Labels.measurable_sign.comp measurable_fst).const_mul _
  have hc : Integrable (fun z : Labels.Γ × Sphere =>
      conjugate (sign b * Labels.sign z.1) (branch R G μ q z)) (Labels.ν.prod σ) :=
    hi.mono (measurable_conjugate.comp_aemeasurable
      (hκ.aemeasurable.prodMk hi.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
      (.of_forall fun z => by
        unfold conjugate
        split_ifs
        · exact le_rfl
        · exact (RCLike.norm_conj _).le)
  have h₁ : ∫ z, Q.field μ z q ∂Labels.ν.prod σ = ∫ z : Labels.Γ × Sphere,
      ((δ * frameSign b μ : ℝ) : ℂ) * conjugate (sign b * Labels.sign z.1) (branch R G μ q z)
        ∂Labels.ν.prod σ :=
    integral_congr_ae (.of_forall fun z => field_transport R b Q (h z.1 z.2) μ q)
  refine (congrArg Complex.re h₁).trans ?_
  rw [integral_const_mul,Complex.re_ofReal_mul]
  refine congrArg (δ * frameSign b μ * ·) ?_
  refine (Complex.reCLM.integral_comp_comm hc).symm.trans
    (Eq.trans ?_ (Complex.reCLM.integral_comp_comm hi))
  exact integral_congr_ae (.of_forall fun z => conjugate_re _ _)

variable {j : ℕ} (w : Fin j → Fin 3) (l : Fin 3) (α β : Fin 4)

/-- **Lemma** `st:fd180-6:transport`. Let f be a strongly measurable family with finite integrated
norm which gives the complex differentiated identity of `V = (d^w B_l)^α_β` on the product, and let
F be a joint spectral representative with `F(γ,0) = 0`. For each sign of the clock one coefficient Q
with the representatives `f^q_γ = δ 𝒞_κ f_γ` and their ordinary radial values represents the same
entry of the export, for all directions and compact sets, with the iterated integral over the angle
and then the label, and also with the integral over the product. -/
theorem transport {f : Labels.Γ → W} (h : WaveIdentity R f (productEntry R w l α β))
    {F : Labels.Γ × Space → ℂ} (hF : Measurable F)
    (hf : ∀ γ, F (γ,0) = 0 ∧ (f γ).rep =ᵐ[volume] fun ξ => F (γ,ξ)) :
    ∃ Q : UnitCoefficient (Labels.sources (R.exportedPhases b)),
      Transported R b α β f F Q ∧ Q.Represents (entry (R.exported b) w l α β) ∧
      ∀ (μ : Fin 4) (K : Set (R.exported b).M), IsCompact K →
        Connection.D (𝓡∂ 4) ((R.exported b).C.e μ) (entry (R.exported b) w l α β)
          =ᵐ[(R.exported b).dV.restrict K]
            ⇑(Complex.reCLM.compLpL 2 ((R.exported b).dV.restrict K)
              (∫ z, Q.classes μ K z ∂Labels.ν.prod σ)) := by
  obtain ⟨C₀,hc,hb⟩ := exists_lapse_bound R b
  let F' : Labels.Γ × Space → ℂ := fun z =>
    (entrySign b α β : ℂ) * conjugate (sign b * Labels.sign z.1) (F z)
  have hF' : Measurable F' := (measurable_conjugate.comp
    (((Labels.measurable_sign.comp measurable_fst).const_mul (sign b)).prodMk hF)).const_mul _
  let c' := exportedCoefficients b α β h.strong h.finite
  have hr (γ : Labels.Γ) : ⇑(c'.z γ) =ᵐ[volume] W.weight fun ξ => F' (γ,ξ) :=
    exportedClass_rep b α β (hf γ).2
  obtain ⟨Q₀,hQ₀⟩ := exists_ordinary (c := c') hF' (.of_forall hr)
  let Q : UnitCoefficient (Labels.sources (R.exportedPhases b)) :=
    { c := c'
      strong := W.store.continuous.comp_stronglyMeasurable (exportedClass_strong b α β h.strong)
      f := F'
      measurable := hF'
      rep := .of_forall hr
      profile := Q₀ }
  obtain ⟨G,hG,hv,hi⟩ := h.identity
  let P' : Plancherel.Joint c' :=
    { value := fun z => (entrySign b α β : ℂ) * conjugate (sign b * Labels.sign z.1.1)
        (G (z.1.1,(z.1.2,sign b * Labels.sign z.1.1 * z.2)))
      measurable := by
        have hκ : Measurable fun z : (Labels.Γ × Sphere) × ℝ => sign b * Labels.sign z.1.1 :=
          (Labels.measurable_sign.comp measurable_fst.fst).const_mul _
        exact (measurable_conjugate.comp (hκ.prodMk (hG.comp (measurable_fst.fst.prodMk
          (measurable_fst.snd.prodMk (hκ.mul measurable_snd)))))).const_mul _
      rep := by
        filter_upwards [hv] with γ hγ
        exact (transform_conjugateClass (kappa_cases b γ) (entrySign b α β) (f γ) hγ).symm }
  have key := represents_of_scalar hc hb Q P' (entry_smooth (R.exported b) w l α β) fun μ => by
    refine Eventually.filter_mono (congrArg ae (R.exported_volume b)).le ?_
    filter_upwards [hi μ] with q hq
    refine (entry_derivative R b w l α β μ q).trans ?_
    refine Eq.trans ?_ (field_integral R b (withProfile Q P') (fun γ θ v => rfl) μ q hq.1).symm
    refine congrArg (frameSign b α * frameSign b β * frameSign b μ * ·) ?_
    rw [integral_prod _ hq.1,← hq.2,Complex.ofReal_re]
  refine ⟨Q,⟨fun γ ξ => rfl,fun γ => ?_,hr,exportedClass_norm b α β,lintegral_congr fun γ =>
    enorm_eq_iff_norm_eq.mpr (exportedClass_norm b α β γ),hQ₀⟩,key.1,key.2⟩
  change (entrySign b α β : ℂ) * conjugate (sign b * Labels.sign γ) (F (γ,0)) = 0
  rw [(hf γ).1,conjugate_zero,mul_zero]

end Product

end Curvature.LowReference.LabelTransport
