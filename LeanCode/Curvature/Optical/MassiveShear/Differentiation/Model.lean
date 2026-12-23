import Curvature.Optical.MassiveShear.Differentiation.Invert
import Curvature.Optical.MassiveShear.Differentiation.Spaces
import Curvature.Optical.MassiveShear.Differentiation.Uniform

/-!
# Regular solutions of families of planar systems

For `st:a19-massive-shear:differentiation`. The coefficients depend smoothly on parameters and on
translations of the plane, with bounds that are uniform in the plane, and continuously on the time.
When the systems are uniquely solvable in `H¹`, the solution is an orbit under the translations, so
it has a representative that is smooth in the parameters and in the plane, continuously in time.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class Hs axis)

variable {J Q W U₀ : Type} [TopologicalSpace J] [FirstCountableTopology J] [CompactSpace J]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]

/-- A smooth family of operators composed with a fixed one. -/
theorem smooth_comp {P E₀ E F G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E₀ →L[ℝ] F →L[ℝ] G) (K : E →L[ℝ] F) {a : P → E₀} {O : Set P} (ha : ContDiffOn ℝ ∞ a O) :
    ContDiffOn ℝ ∞ (fun p => (L (a p)).comp K) O :=
  (L.contDiff.comp_contDiffOn ha).clm_comp contDiffOn_const

section Paths

variable (β : U₀ →L[ℝ] W →L[ℝ] W)

/-- The path of an element of `H¹` under a fixed bounded map. -/
def post (J : Type) [TopologicalSpace J] (T : Hs 1 2 W →L[ℂ] L2Class 2 W) :
    C(J,Hs 1 2 W) →L[ℝ] C(J,L2Class 2 W) := (T.restrictScalars ℝ).compLeftContinuous ℝ J

omit [FirstCountableTopology J] [CompactSpace J] [CompleteSpace W] in
theorem post_apply (T : Hs 1 2 W →L[ℂ] L2Class 2 W) (h : C(J,Hs 1 2 W)) (t : J) :
    post J T h t = T (h t) := rfl

/-- The system on continuous paths. -/
def systemPath (a : Fin 2 → J × X →ᵇ U₀) (b : J × X →ᵇ U₀) :
    C(J,Hs 1 2 W) →L[ℝ] C(J,L2Class 2 W) :=
  ∑ i, (multiply J β (a i)).comp (post J (grad₁ i)) + (multiply J β b).comp (post J value₁)

theorem systemPath_apply (a : Fin 2 → J × X →ᵇ U₀) (b : J × X →ᵇ U₀) (h : C(J,Hs 1 2 W)) (t : J) :
    systemPath β a b h t = system β (fun i => slice U₀ t (a i)) (slice U₀ t b) (h t) := by
  rw [system_apply]
  simp only [systemPath,add_apply,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousMap.add_apply,ContinuousMap.sum_apply,multiply_apply,post_apply]

end Paths

/-- A family of planar systems which is smooth in the parameters and under translations. -/
structure Data (β : U₀ →L[ℝ] W →L[ℝ] W) (O : Set Q) (A : Fin 2 → J → Q × X → U₀)
    (B : J → Q × X → U₀) (f : J → Q × X → W) (ρ : X → ℝ) : Prop where
  isOpen : IsOpen O
  first : ∀ i, Uniform (O ×ˢ univ) fun (p : Q × X) (z : J × X) => A i z.1 (p.1,z.2+p.2)
  zero : Uniform (O ×ˢ univ) fun (p : Q × X) (z : J × X) => B z.1 (p.1,z.2+p.2)
  weight : MemLp ρ 2 volume
  continuous : Continuous ρ
  pos : ∀ y, 0 < ρ y
  source : Uniform (O ×ˢ univ) fun (p : Q × X) (z : J × X) => (ρ z.2)⁻¹ • f z.1 (p.1,z.2+p.2)
  solvable : ∀ q ∈ O, ∃ C : ℝ, ∀ t, ∀ (a : Fin 2 → X →ᵇ U₀) (b : X →ᵇ U₀),
    (∀ i y, a i y = A i t (q,y)) → (∀ y, b y = B t (q,y)) → Solvable β a b C

namespace Data

variable {β : U₀ →L[ℝ] W →L[ℝ] W} {O : Set Q} {A : Fin 2 → J → Q × X → U₀} {B : J → Q × X → U₀}
    {f : J → Q × X → W} {ρ : X → ℝ}

/-- The solution of a smooth family of uniquely solvable systems. -/
theorem solve (h : Data β O A B f ρ) :
    ∃ (V : Q × X → C(J,L2Class 2 W)) (F : Q × X → C(J,W)), Represents O V F ∧
      ∀ q ∈ O, ∀ t y, ∑ i, β (A i t (q,y)) (fderiv ℝ (fun y => F (q,y) t) y (axis i)) +
        β (B t (q,y)) (F (q,y) t) = f t (q,y) := by
  have hO : IsOpen (O ×ˢ (univ : Set X)) := h.isOpen.prod isOpen_univ
  choose a has haz using h.first
  obtain ⟨b,hbs,hbz⟩ := h.zero
  obtain ⟨f₀,hfs,hfz⟩ := h.source
  let ρ₂ : L2Class 2 ℝ := h.weight.toLp ρ
  let g (p : Q × X) : C(J,L2Class 2 W) := spread J W ρ₂ (f₀ p)
  have ha (i : Fin 2) (p : Q × X) (hp : p ∈ O ×ˢ (univ : Set X)) (t : J) (y : X) :
      slice U₀ t (a i p) y = A i t (p.1,y+p.2) := haz i p hp (t,y)
  have hb (p : Q × X) (hp : p ∈ O ×ˢ (univ : Set X)) (t : J) (y : X) :
      slice U₀ t (b p) y = B t (p.1,y+p.2) := hbz p hp (t,y)
  have hg (p : Q × X) (hp : p ∈ O ×ˢ (univ : Set X)) (t : J) :
      ⇑(g p t) =ᵐ[volume] fun y => f t (p.1,y+p.2) := by
    filter_upwards [spread_ae ρ₂ (f₀ p) t,h.weight.coeFn_toLp] with y h₁ h₂
    rw [h₁,hfz p hp (t,y),h₂,smul_inv_smul₀ (h.pos y).ne']
  have h₀ (q : Q) (hq : q ∈ O) (y : X) : (q,y) ∈ O ×ˢ (univ : Set X) := ⟨hq,mem_univ _⟩
  have hs (p : Q × X) (hp : p ∈ O ×ˢ (univ : Set X)) : ∃ C : ℝ, ∀ t,
      Solvable β (fun i => slice U₀ t (a i p)) (slice U₀ t (b p)) C := by
    obtain ⟨C,hC⟩ := h.solvable p.1 hp.1
    refine ⟨C,fun t => (hC t (fun i => slice U₀ t (a i (p.1,0))) (slice U₀ t (b (p.1,0)))
      (fun i y => ?_) fun y => ?_).translate β (s := p.2) (fun i y => ?_) fun y => ?_⟩
    · rw [ha i (p.1,0) (h₀ _ hp.1 0),add_zero]
    · rw [hb (p.1,0) (h₀ _ hp.1 0),add_zero]
    · rw [ha i p hp,ha i (p.1,0) (h₀ _ hp.1 0),add_zero]
    · rw [hb p hp,hb (p.1,0) (h₀ _ hp.1 0),add_zero]
  have hM : ContDiffOn ℝ ∞ (fun p => systemPath β (fun i => a i p) (b p)) (O ×ˢ univ) := by
    have h₁ (i : Fin 2) := smooth_comp (multiply J β) (post J (grad₁ i)) (has i)
    have h₂ := smooth_comp (multiply J β) (post J value₁) hbs
    exact (ContDiffOn.sum fun i _ => h₁ i).add h₂
  have hgs : ContDiffOn ℝ ∞ g (O ×ˢ univ) :=
    (ContinuousLinearMap.contDiff (spread J W ρ₂)).comp_contDiffOn hfs
  have hbij (p : Q × X) (hp : p ∈ O ×ˢ (univ : Set X)) :
      Function.Bijective (systemPath β (fun i => a i p) (b p)) := by
    obtain ⟨C,hC⟩ := hs p hp
    exact path_bijective (systemPath_apply β _ _) (fun t => (hC t).bound) fun t => (hC t).onto
  obtain ⟨u,hu,he⟩ := smooth_solution hM hbij hgs
  have het (p : Q × X) (hp : p ∈ O ×ˢ (univ : Set X)) (t : J) :
      system β (fun i => slice U₀ t (a i p)) (slice U₀ t (b p)) (u p t) = g p t := by
    rw [← systemPath_apply]
    exact congrArg (fun k : C(J,L2Class 2 W) => k t) (he p hp)
  let T₀ : C(J,Hs 1 2 W) →L[ℝ] C(J,L2Class 2 W) := post J value₁
  let V (p : Q × X) : C(J,L2Class 2 W) := T₀ (u p)
  have hV₀ : ContDiffOn ℝ ∞ V (O ×ˢ univ) := T₀.contDiff.comp_contDiffOn hu
  have hV : Orbit O V := by
    refine ⟨hV₀,fun q hq s t => ?_⟩
    change value₁ (u (q,s) t) = translate s (value₁ (u (q,0) t))
    rw [← value₁_translate]
    congr 1
    obtain ⟨C,hC⟩ := hs (q,s) (h₀ q hq s)
    refine sub_eq_zero.mp (norm_le_zero_iff.mp (((hC t).bound _).trans_eq ?_))
    rw [map_sub,het _ (h₀ q hq s),system_translate β (a := fun i => slice U₀ t (a i (q,0)))
      (b := slice U₀ t (b (q,0))) (fun i y => ?_) (fun y => ?_),het _ (h₀ q hq 0),
      sub_eq_zero.mpr,norm_zero,mul_zero]
    · refine Lp.ext ((hg _ (h₀ q hq s) t).trans (EventuallyEq.symm ?_))
      refine (translate_of (hg _ (h₀ q hq 0) t) s).trans (.of_forall fun y => ?_)
      simp only [add_zero]
    · rw [ha i _ (h₀ q hq s),ha i _ (h₀ q hq 0),add_zero]
    · rw [hb _ (h₀ q hq s),hb _ (h₀ q hq 0),add_zero]
  have hF := Represents.exists_of hV h.isOpen
  refine ⟨V,valuePath V,hF,fun q hq t => ?_⟩
  have hc₀ : Continuous fun y : X => (t,y) := by fun_prop
  have hcA (i : Fin 2) : Continuous fun y => A i t (q,y) := by
    simpa only [Function.comp_def,add_zero] using ((h.first i).value (h₀ q hq 0)).comp hc₀
  have hcB : Continuous fun y => B t (q,y) := by
    simpa only [Function.comp_def,add_zero] using (h.zero.value (h₀ q hq 0)).comp hc₀
  have hcd (i : Fin 2) : Continuous fun y =>
      fderiv ℝ (fun y => valuePath V (q,y) t) y (axis i) := by
    simp only [hF.fderiv_right h.isOpen hq]
    exact (hF.dir h.isOpen _).slice_continuous h.isOpen hq t
  have hcF := hF.slice_continuous h.isOpen hq t
  have hd (i : Fin 2) : ⇑(grad₁ i (u (q,0) t)) =ᵐ[volume]
      fun y => fderiv ℝ (fun y => valuePath V (q,y) t) y (axis i) := by
    have h₁ : grad₁ i (u (q,0) t) = dir (0,axis i) V (q,0) t :=
      class_ext ((grad₁_eq i _).trans (hV.frequency h.isOpen i (p := (q,0)) hq t).symm)
    rw [h₁]
    refine ((hF.dir h.isOpen (0,axis i)).ae q hq t).trans (.of_forall fun y => ?_)
    exact (hF.fderiv_right h.isOpen hq y t (axis i)).symm
  have hcf : Continuous fun y => f t (q,y) := by
    refine (h.continuous.smul ((h.source.value (h₀ q hq 0)).comp hc₀)).congr fun y => ?_
    simp only [Function.comp_def,add_zero]
    exact smul_inv_smul₀ (h.pos y).ne' _
  have hl : Continuous fun y => ∑ i, β (A i t (q,y))
      (fderiv ℝ (fun y => valuePath V (q,y) t) y (axis i)) +
        β (B t (q,y)) (valuePath V (q,y) t) :=
    (continuous_finsetSum _ fun i _ => (β.continuous.comp (hcA i)).clm_apply (hcd i)).add
      ((β.continuous.comp hcB).clm_apply hcF)
  refine congrFun ((Continuous.ae_eq_iff_eq volume hl hcf).mp ?_)
  have h₁ := system_ae β (fun i => slice U₀ t (a i (q,0))) (slice U₀ t (b (q,0))) (u (q,0) t)
  rw [het _ (h₀ q hq 0)] at h₁
  filter_upwards [h₁,hg _ (h₀ q hq 0) t,hd 0,hd 1,hF.ae q hq t] with y e₁ e₂ e₃ e₄ e₅
  rw [e₂] at e₁
  simp only [Fin.sum_univ_two] at e₁ ⊢
  rw [ha 0 _ (h₀ q hq 0),ha 1 _ (h₀ q hq 0),hb _ (h₀ q hq 0),e₃,e₄,
    show value₁ (u (q,0) t) y = V (q,0) t y from rfl,e₅] at e₁
  simp only [add_zero] at e₁
  exact e₁.symm

end Data

end Curvature.Optical.MassiveShear.Differentiation
