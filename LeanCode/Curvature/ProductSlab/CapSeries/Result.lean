import Curvature.ProductSlab.CapSeries.Restrict

/-!
# Signed first derivatives and paired spatial derivatives

Lemma `st:fd161-2:cap-series`. For the completed wave from `(z,F)` on `I = [a,b]` take a strongly
measurable representative g of the corrected source and `h_s = h_s(F̂)`. The coefficients
`λ⁻¹(h_in)_σ`, born at a, and `λ⁻¹(h_s)_σ`, born at s, form a strongly measurable family in W with
budget P. The four first derivatives over I are the cut integrals of the radial-integral lemma for
this family. The path `A(t)h_in + ∫_0^S χ_s(t)A(t)h_s ds` extends the wave to the prefix. Its
position has the paired birth representation by `h_in` and `h_s`, with paired budget P.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse.ShortData

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (W product transform)
open FixedPhase
open Fourier.ProductL2 (slice)
open Restart.Completed (HomOne Graph)
open Wave.Normal

variable {S : ℝ} {D : ProductSlab.Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N}
    {C_S Kb : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] (P : ShortData h C_S Kb X) (I : Window S) (z : Graph (chartWeight η))
    (F : HomForcing I.a I.b)

/-- The signed coefficients `f_σ = λ⁻¹(h_in)_σ` and `f_{(σ,s)} = λ⁻¹(h_s(g))_σ`. -/
def signed (g : ℝ → HomOne) : (capLabels I).Γ → W :=
  capFamily I P.impulse (P.initial I z) (P.impulse.birth g)

/-- The budget `P = ∫_Γ ‖f_γ‖_W dν`. -/
def signedBudget (g : ℝ → HomOne) : ℝ := ∫ γ, ‖P.signed I z g γ‖ ∂(capLabels I).ν

/-- The pair family `h_in` at the initial point and `h_s(g)` for `s ∈ I`, zero elsewhere. -/
def pairs (g : ℝ → HomOne) : Births S → X :=
  paired (P.initial I z) (spread₀ I (P.impulse.birth g))

/-- The extension `Y(t) = A(t)h_in + ∫_0^S χ_s(t)A(t)h_s ds` to the prefix. -/
def extension (g : ℝ → HomOne) : C(Icc 0 S, Graph (chartWeight η)) :=
  pairedPath P.impulse (P.initial I z) (spread₀ I (P.impulse.birth g))

/-- The conclusions on the closed interval I. -/
structure CapSeries (g : ℝ → HomOne) : Prop where
  measurable : StronglyMeasurable (P.signed I z g)
  integrable : Integrable (P.signed I z g) (capLabels I).ν
  budget : ENNReal.ofReal (P.signedBudget I z g) ≤
    ENNReal.ofReal (√2 * P.C_i * (1 + 2 * P.q I)) *
      (ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) z) +
        ENNReal.ofReal P.M_n * sliceMass D.toFramed I F)
  /-- The four first derivatives of the wave over I are the cut integrals with births `s_γ` and
  upper cut b, as classes on the cylinders, on the slices and as absolutely convergent scalar
  integrals. -/
  derivative : ∀ (L : ℝ) (j : Fin 4) {G : (capLabels I).Γ × (Sphere × ℝ) → ℂ}, Measurable G →
    (∀ᵐ γ ∂(capLabels I).ν, transform (P.signed I z g γ) =ᵐ[product] fun x => G (γ,x)) →
    let μ := h.slab.product.volumeOn (cylinder S L)
    let H := h.slab.product.cutKernel j (capBirth I) I.b (capSign I) G
    let E := ∫ w, slice μ H w ∂(capLabels I).ν.prod Angular.σ
    Integrable (slice μ H) ((capLabels I).ν.prod Angular.σ) ∧
    E = windowed Prod.fst I.a I.b (frameClass h.slab L (legField j) (P.extension I z g)) ∧
    ∀ᵐ t ∂stripTime I.a I.b, ∀ᵐ x ∂volume.restrict (cube L),
      E (t,x) = (legField j).value h.slab t (P.solution I z F (projIcc I.a I.b I.lt.le t)) x ∧
      Integrable (fun w => H (w,(t,x))) ((capLabels I).ν.prod Angular.σ) ∧
      (legField j).value h.slab t (P.solution I z F (projIcc I.a I.b I.lt.le t)) x =
        ∫ γ, ∫ θ, H ((γ,θ),(t,x)) ∂Angular.σ ∂(capLabels I).ν
  extends_solution : (P.extension I z g).comp (windowIn I) = P.solution I z F
  extension_apply : ∀ t, P.extension I z g t = P.impulse.A t (P.initial I z) +
    ∫ s, mask ℂ s t • P.impulse.A t (spread₀ I (P.impulse.birth g) s) ∂stripTime 0 S
  representation : P.atoms.BirthRepresentation
    (stripDist 0 S (graphPosition h.slab.lt.le (P.extension I z g))) (P.pairs I z g)
  paired_budget : Integrable (fun γ => P.atoms.budget (P.pairs I z g γ)) (birthMeasure S) ∧
    ∫ γ, P.atoms.budget (P.pairs I z g γ) ∂birthMeasure S = P.signedBudget I z g

variable {I} {g : ℝ → HomOne}

theorem extension_window (he : g =ᵐ[stripTime I.a I.b] P.corrected I (z,F)) :
    (P.extension I z g).comp (windowIn I) = P.solution I z F := by
  have h₁ := cutWindow_congr P.impulse.orbits (P.impulse.birth_source (P.corrected I (z,F)))
    (P.impulse.birth_congr he)
  exact ContinuousMap.ext fun t => congrArg (P.impulse.path (P.initial I z) (windowIn I t) + ·)
    (congrArg (fun y : C(Icc I.a I.b, Graph (chartWeight η)) => y t) h₁)

theorem birth_window (he : g =ᵐ[stripTime I.a I.b] P.corrected I (z,F)) :
    Integrable (P.impulse.birth g) (stripTime I.a I.b) :=
  (P.impulse.birth_source (P.corrected I (z,F))).congr (P.impulse.birth_congr he).symm

theorem signed_budget (he : g =ᵐ[stripTime I.a I.b] P.corrected I (z,F)) :
    ENNReal.ofReal (P.signedBudget I z g) ≤ ENNReal.ofReal (√2 * P.C_i * (1 + 2 * P.q I)) *
      (ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) z) +
        ENNReal.ofReal P.M_n * sliceMass D.toFramed I F) := by
  refine (capFamily_le I P.impulse (P.birth_window z F he)).trans ?_
  have h₁ : ∫⁻ s in Icc I.a I.b, ‖P.impulse.birth g s‖ₑ =
      ∫⁻ s in Icc I.a I.b, ‖P.impulse.birth (P.corrected I (z,F)) s‖ₑ :=
    lintegral_congr_ae ((P.impulse.birth_congr he).mono fun s hs => congrArg _ hs)
  rw [h₁,mul_assoc √2,ENNReal.ofReal_mul (Real.sqrt_nonneg 2),mul_assoc (ENNReal.ofReal √2)]
  exact mul_le_mul_right (P.corrected_mass I z F) _

/-- The conclusions hold for every strongly measurable representative of the corrected source. -/
theorem capSeries (hg : StronglyMeasurable g)
    (he : g =ᵐ[stripTime I.a I.b] P.corrected I (z,F)) : P.CapSeries I z F g := by
  have hk := P.birth_window z F he
  have hz := spread₀_integrable (W := I) hk
  have hf : Integrable (P.signed I z g) (capLabels I).ν := capFamily_integrable I P.impulse hk
  have hw := P.extension_window z F he
  refine ⟨capFamily_measurable I P.impulse (P.impulse.birth_measurable hg),hf,
    P.signed_budget z F he,fun L j G hG hr => ?_,hw,fun t => ?_,
    P.paired_representation ((P.impulse.birth_measurable hg).indicator measurableSet_Icc) hz,?_,?_⟩
  · have H : h.slab.product.Eikonal := h.slab.product_regular.eikonal h.slab.lt
    obtain ⟨C,hC⟩ := H.exists_cap_bound L
    have hi := radial_integral H L (fun j ε f => (hC.2 j ε f).2) (capBirth_measurable I)
      (capSign_measurable I) hf I.b j hG hr
    have hs : ∫ w, slice (h.slab.product.volumeOn (cylinder S L))
        (h.slab.product.cutKernel j (capBirth I) I.b (capSign I) G) w
          ∂(capLabels I).ν.prod Angular.σ =
        windowed Prod.fst I.a I.b (frameClass h.slab L (legField j) (P.extension I z g)) :=
      hi.2.2.2.2.1.2.trans (window_series P.impulse H I L j hk hi.2.2.2.2.1.1).symm
    refine ⟨hi.2.2.1.1,hs,?_⟩
    have h₁ := ae_mono (Measure.restrict_mono_set volume I.sub)
      (h.slab.slices_of_ae L (hi.2.2.2.2.2.1.1.and hi.2.2.2.2.2.1.2))
    filter_upwards [h₁,window_slices I L hw (legField j)] with t k₁ k₂
    filter_upwards [k₁,k₂] with x l₁ l₂
    rw [← hs] at l₂
    exact ⟨l₂,l₁.1,l₂.symm.trans l₁.2⟩
  · exact congrArg (P.impulse.A t (P.initial I z) + ·) (cutPath_apply P.impulse.orbits hz t)
  · exact (P.atoms.birth_budget (paired_integrable hz)).1
  · refine (integral_congr_ae (.of_forall fun γ =>
      capBudget_atoms P.impulse P.atoms P.spectral_eq _)).trans ?_
    exact paired_budget I P.impulse hk

/-- Lemma `st:fd161-2:cap-series`. There is a strongly measurable representative of the corrected
source, and all conclusions hold for each. On a closed subinterval the construction from the state
at the left end and the restricted source gives the restricted wave, with the same coefficients
almost everywhere and no larger budget. An interval of positive length in I uses its closure
`[c,d]`. The state at c is the limit of the wave, and almost every time of `[c,d]` is in the
interval. -/
theorem cap_series (I : Window S) (z : Graph (chartWeight η)) (F : HomForcing I.a I.b) :
    (∃ g, StronglyMeasurable g ∧ g =ᵐ[stripTime I.a I.b] P.corrected I (z,F)) ∧
    ∀ g, StronglyMeasurable g → g =ᵐ[stripTime I.a I.b] P.corrected I (z,F) →
      P.CapSeries I z F g ∧
      (∀ (V : Window S) (hV : Icc V.a V.b ⊆ Icc I.a I.b),
        (∀ t : Icc V.a V.b, P.solution V (P.stateAt z F hV) (shrink hV F) t =
          P.solution I z F ⟨t,hV t.2⟩) ∧
        g =ᵐ[stripTime V.a V.b] P.corrected V (P.stateAt z F hV,shrink hV F) ∧
        ∀ g', StronglyMeasurable g' →
          g' =ᵐ[stripTime V.a V.b] P.corrected V (P.stateAt z F hV,shrink hV F) →
            P.CapSeries V (P.stateAt z F hV) (shrink hV F) g' ∧
            P.signedBudget V (P.stateAt z F hV) g' ≤ P.signedBudget I z g) ∧
      ∀ J : Set ℝ, J.OrdConnected → J.Nontrivial → J ⊆ Icc I.a I.b →
        ∃ (V : Window S) (hV : Icc V.a V.b ⊆ Icc I.a I.b), closure J = Icc V.a V.b ∧
          J ⊆ Icc V.a V.b ∧ volume.restrict J = stripTime V.a V.b ∧ (𝓝[J] V.a).NeBot ∧
          Tendsto (fun t => P.solution I z F (projIcc I.a I.b I.lt.le t)) (𝓝[J] V.a)
            (𝓝 (P.stateAt z F hV)) := by
  refine ⟨⟨P.corrected I (z,F),Lp.stronglyMeasurable _,.rfl⟩,fun g hg he =>
    ⟨P.capSeries z F hg he,fun V hV => ⟨P.solution_state z F hV,
      ((P.correction I z F).2.2.2.2 V hV).2 g he,fun g' hg' he' => ⟨P.capSeries _ _ hg' he',
        P.budget_state z F hV he he'⟩⟩,fun J hJ hn hs => ?_⟩⟩
  obtain ⟨V,hc,-,hi,hm⟩ := exists_window hJ hn (hs.trans I.sub)
  have hV : Icc V.a V.b ⊆ Icc I.a I.b := hc ▸ closure_minimal hs isClosed_Icc
  have hl : V.a ∈ closure J := hc ▸ left_mem_Icc.mpr V.lt.le
  refine ⟨V,hV,hc,hi,hm,mem_closure_iff_nhdsWithin_neBot.mp hl,?_⟩
  have hf : Continuous fun t => P.solution I z F (projIcc I.a I.b I.lt.le t) :=
    (P.solution I z F).continuous.comp continuous_projIcc
  have h₁ := hf.tendsto V.a
  rw [projIcc_of_mem I.lt.le (hV (left_mem_Icc.mpr V.lt.le))] at h₁
  exact h₁.mono_left nhdsWithin_le_nhds

end Curvature.ProductSlab.Impulse.ShortData
