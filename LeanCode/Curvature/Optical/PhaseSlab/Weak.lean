import Curvature.Optical.PhaseSlab.Measures
import Curvature.Optical.PhaseSlab.Norms
import Curvature.Sobolev.WeakDerivative

/-!
# The screen as a tangent plane and weak derivatives along the sections

For `st:fm136-1:optical-slab`. The screen is the tangent plane of the section, and the section area
is the area of the screen metric. The weak covariant derivative of a sectional class is defined by
its components in the charts of the section and the product charts. It depends on the classes only,
and for smooth fields it is the classical derivative. Its length uses the observer metric.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin slotAction)
open ClosedData (coords)
open Slab (side coord)
open Coarea.RegularLevel (Free level)
open Sobolev (HasWeakDeriv)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)
    {t s : ℝ} {θ : A} {r : ℕ}

local notation "𝓢" => 𝓘(ℝ,E)
local notation "𝓕" => 𝓘(ℝ,Free E)

/-- The section `{u_ω = s} ∩ Σ_t` as a subspace of the slice. -/
abbrev Cut (t s : ℝ) (θ : A) := level univ (fun x => P.u (t,x,θ)) s

section Tangent

variable (ht : t ∈ J.carrier) (hθ : θ ∈ O)
include ht hθ

/-- The screen is the tangent plane of the section. -/
theorem section_tangent (x : Cut P t s θ) (v : E) :
    letI := ((regular P ht hθ).embedded s).charted
    (∃ w, mfderiv 𝓕 𝓢 (Subtype.val : Cut P t s θ → M) x w = v) ↔
      ((0:ℝ),v) ∈ screen P (t,x.val) θ := by
  obtain ⟨X,hX⟩ := (regular P ht hθ).adapted (mem_univ x.val)
  rw [mem_screen P (p := (t,x.val)) ht hθ]
  exact (X.tangent_iff ((regular P ht hθ).embedded s) x hX v).trans
    ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

/-- The section area is the volume of the metric which the screen metric induces on the section. -/
theorem section_metric (x : Cut P t s θ) :
    letI := ((regular P ht hθ).embedded s).charted
    ∀ v w : TangentSpace 𝓕 x, inducedField 𝓕 𝓢 (Subtype.val : Cut P t s θ → M) (D.h t) x v w =
      D.metric (t,x.val) (0,mfderiv 𝓕 𝓢 (Subtype.val : Cut P t s θ → M) x v)
        (0,mfderiv 𝓕 𝓢 (Subtype.val : Cut P t s θ → M) x w) := by
  letI := ((regular P ht hθ).embedded s).charted
  intro v w
  rw [metric_slice D,mul_zero,zero_add]
  rfl

end Tangent

/-- The coordinate vector `∂_v` of a chart of the section, a slice vector. -/
def tangentOf (ψ : OpenPartialHomeomorph (Cut P t s θ) (Free E)) (y v : Free E) : E :=
  mfderiv 𝓕 𝓢 (fun y => (ψ.symm y).val) y v

/-- The components of a spacetime tensor along the section. -/
def comps (χ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph (Cut P t s θ) (Free E))
    (F : M → (ℝ × E) [×r]→L[ℝ] ℝ) (y : Free E) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  AngularGeometry.pull (frame χ (t,(ψ.symm y).val)).inverse (F (ψ.symm y).val)

/-- `W` is the weak covariant derivative of `F` along the section. In the charts one has
`∂_v F = D_v F + Γ(∂_v)·F` weakly, where the last term is the action on the slots. -/
def WeakAlong (ht : t ∈ J.carrier) (hθ : θ ∈ O) (s : ℝ) (F : M → (ℝ × E) [×r]→L[ℝ] ℝ)
    (W : M → E →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ) : Prop :=
  letI := ((regular P ht hθ).embedded s).charted
  ∀ ψ ∈ maximalAtlas 𝓕 ∞ (Cut P t s θ), ∀ χ ∈ maximalAtlas 𝓢 ∞ M,
    (∀ x ∈ ψ.source, x.val ∈ χ.source) → ∀ v : Free E,
      HasWeakDeriv volume ⟨ψ.target,ψ.open_target⟩ [v] (comps P χ ψ F) fun y =>
        comps P χ ψ (fun x => W x (tangentOf P ψ y v)) y +
          slotAction (E := ℝ × E) r (D.ΓIn χ (coords χ (t,(ψ.symm y).val))
            (frame χ (t,(ψ.symm y).val) (0,tangentOf P ψ y v))) (comps P χ ψ F y)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
private theorem tensor_diff {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SmoothTensor J T)
    {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) {p : ℝ × M}
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) :
    DifferentiableWithinAt ℝ (repT χ T) (side J.carrier E) (coords χ p) := by
  have hz : coords χ p ∈ region J χ := mem_region.mpr ⟨hp,χ.map_source hx⟩
  exact (((hT χ hχ) _ hz).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _
    ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _,χ.map_source hx⟩))
      ).differentiableWithinAt (by simp)

/-- For smooth fields the weak derivative is the covariant derivative of the slab. -/
theorem weak_of_smooth (ht : t ∈ J.carrier) (hθ : θ ∈ O) (s : ℝ)
    {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} (hT : SmoothTensor J T) :
    WeakAlong P ht hθ s (fun x => T (t,x))
      fun x => (D.covT (t,x) T).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  letI := ((regular P ht hθ).embedded s).charted
  letI := ((regular P ht hθ).embedded s).manifold
  intro ψ hψ χ hχ hs v
  let ι : Free E → M := fun y => (ψ.symm y).val
  let c : Free E → ℝ × E := fun y => (t,χ (ι y))
  have hι : ContMDiffOn 𝓕 𝓢 ∞ ι ψ.target :=
    ((regular P ht hθ).embedded s).inclusion_smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hψ)
  have hsrc {y : Free E} (hy : y ∈ ψ.target) : ι y ∈ χ.source := hs _ (ψ.map_target hy)
  have hκ : ContDiffOn ℝ ∞ (fun y => χ (ι y)) ψ.target :=
    ((contMDiffOn_of_mem_maximalAtlas hχ).comp hι fun y hy => hsrc hy).contDiffOn
  have hc : ContDiffOn ℝ ∞ c ψ.target := contDiffOn_const.prodMk hκ
  have hm : MapsTo c ψ.target (region J χ) :=
    fun y hy => ⟨⟨ht,mem_univ _⟩,mem_univ _,χ.map_source (hsrc hy)⟩
  have he : EqOn (repT χ T ∘ c) (comps P χ ψ fun x => T (t,x)) ψ.target := fun y hy => by
    exact repT_coords (p := (t,ι y)) (hsrc hy) T
  have hg : ContDiffOn ℝ ∞ (comps P χ ψ fun x => T (t,x)) ψ.target :=
    ((hT χ hχ).comp hc hm).congr fun y hy => (he hy).symm
  have hw := Sobolev.hasWeakDeriv_of_contDiffOn (μ := (volume : Measure (Free E)))
    (Ω := ⟨ψ.target,ψ.open_target⟩) (hg.of_le (by simp)) v
  refine hw.congr .rfl ((ae_restrict_iff' ψ.open_target.measurableSet).mpr
    (.of_forall fun y hy => ?_))
  have hx := hsrc hy
  let p : ℝ × M := (t,ι y)
  have hn : ψ.target ∈ 𝓝 y := ψ.open_target.mem_nhds hy
  have hdκ : fderiv ℝ (fun y => χ (ι y)) y v =
      (frame χ p (0,tangentOf P ψ y v)).2 := by
    have h1 : MDifferentiableAt 𝓢 𝓢 χ (ι y) :=
      (((contMDiffOn_of_mem_maximalAtlas hχ) _ hx).contMDiffAt
        (χ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓕 𝓢 ι y :=
      ((hι y hy).contMDiffAt hn).mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓕 𝓢 (χ ∘ ι) y = (mfderiv 𝓢 𝓢 χ (ι y)).comp (mfderiv 𝓕 𝓢 ι y) :=
      mfderiv_comp y h1 h2
    have h4 : mfderiv 𝓕 𝓢 (χ ∘ ι) y = fderiv ℝ (fun y => χ (ι y)) y := mfderiv_eq_fderiv
    exact (DFunLike.congr_fun h4 v).symm.trans (DFunLike.congr_fun h3 v)
  have hd : HasFDerivAt c ((0 : Free E →L[ℝ] ℝ).prod (fderiv ℝ (fun y => χ (ι y)) y)) y :=
    (hasFDerivAt_const t y).prodMk
      ((hκ.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hq : HasFDerivWithinAt (repT χ T) (fderivWithin ℝ (repT χ T) (side J.carrier E)
      (coords χ p)) (side J.carrier E) (c y) :=
    (tensor_diff hT hχ (p := p) ht hx).hasFDerivWithinAt
  have hf : HasFDerivAt (repT χ T ∘ c) ((fderivWithin ℝ (repT χ T) (side J.carrier E)
      (coords χ p)).comp ((0 : Free E →L[ℝ] ℝ).prod (fderiv ℝ (fun y => χ (ι y)) y))) y :=
    HasFDerivWithinAt.comp_hasFDerivAt (g := repT χ T) (f := c) y hq hd
      (by filter_upwards [hn] with z hz using (hm hz).1)
  have hv : ((0 : Free E →L[ℝ] ℝ).prod (fderiv ℝ (fun y => χ (ι y)) y)) v =
      frame χ p (0,tangentOf P ψ y v) := Prod.ext rfl hdκ
  have hl : fderiv ℝ (comps P χ ψ fun x => T (t,x)) y v =
      fderivWithin ℝ (repT χ T) (side J.carrier E) (coords χ p)
        (frame χ p (0,tangentOf P ψ y v)) := by
    rw [← hv]
    exact DFunLike.congr_fun ((hf.congr_of_eventuallyEq
      (by filter_upwards [hn] with z hz using (he hz).symm)).fderiv) v
  have hc' : comps P χ ψ (fun x => D.covT (t,x) T (0,tangentOf P ψ y v)) y =
      D.covTIn χ (repT χ T) (coords χ p) (frame χ p (0,tangentOf P ψ y v)) := by
    ext m
    refine (D.covT_chart hT hχ (p := p) ht hx _ _).trans ?_
    exact congrArg (D.covTIn χ (repT χ T) (coords χ p) (frame χ p (0,tangentOf P ψ y v)))
      (funext fun i => frame_inverse hχ hx (m i))
  change fderiv ℝ (comps P χ ψ fun x => T (t,x)) y v =
    comps P χ ψ (fun x => D.covT (t,x) T (0,tangentOf P ψ y v)) y +
      slotAction (E := ℝ × E) r (D.ΓIn χ (coords χ p) (frame χ p (0,tangentOf P ψ y v)))
        (comps P χ ψ (fun x => T (t,x)) y)
  rw [hl,hc',← he hy]
  exact (sub_add_cancel _ _).symm

section Classes

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- A property which holds almost everywhere on the section holds almost everywhere in every chart
of the section. -/
theorem ae_chart (ht : t ∈ J.carrier) (hθ : θ ∈ O) {q : M → Prop}
    (hq : ∀ᵐ x ∂sectionArea P t s θ, q x) :
    letI := ((regular P ht hθ).embedded s).charted
    ∀ ψ ∈ maximalAtlas 𝓕 ∞ (Cut P t s θ),
      ∀ᵐ y ∂(volume : Measure (Free E)).restrict ψ.target, q (ψ.symm y).val := by
  letI := ((regular P ht hθ).embedded s).charted
  letI := ((regular P ht hθ).embedded s).manifold
  intro ψ hψ
  rw [sectionArea_eq P ht hθ] at hq
  have h1 : ∀ᵐ x ∂(regular P ht hθ).area s, q x.val :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable hq
  let B : Set (Cut P t s θ) := {x | x ∈ ψ.source ∧ ¬q x.val}
  have hB : (regular P ht hθ).area s B = 0 := measure_mono_null (fun x hx => hx.2) (ae_iff.mp h1)
  have h2 : volume (ψ '' B) = 0 := (Coarea.chart_null_iff _
    ((regular P ht hθ).induced s) hψ fun x hx => hx.1).mp hB
  rw [ae_restrict_iff' ψ.open_target.measurableSet,ae_iff]
  refine measure_mono_null (fun y hy => ?_) h2
  obtain ⟨h3,h4⟩ := not_forall.mp hy
  exact ⟨ψ.symm y,⟨ψ.map_target h3,h4⟩,ψ.right_inv h3⟩

/-- The weak derivative is a property of the classes on the section. -/
theorem WeakAlong.congr {ht : t ∈ J.carrier} {hθ : θ ∈ O}
    {F F' : M → (ℝ × E) [×r]→L[ℝ] ℝ} {W W' : M → E →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ}
    (h : WeakAlong P ht hθ s F W) (hF : ∀ᵐ x ∂sectionArea P t s θ, F x = F' x)
    (hW : ∀ᵐ x ∂sectionArea P t s θ, W x = W' x) : WeakAlong P ht hθ s F' W' := by
  letI := ((regular P ht hθ).embedded s).charted
  intro ψ hψ χ hχ hs v
  have h1 := ae_chart P ht hθ hF ψ hψ
  have h2 := ae_chart P ht hθ hW ψ hψ
  refine (h ψ hψ χ hχ hs v).congr ?_ ?_
  · filter_upwards [h1] with y hy
    rw [comps,comps,hy]
  · filter_upwards [h1,h2] with y hy hy'
    simp only [comps,hy,hy']

end Classes

section Length

variable {p : ℝ × M} {e : Fin 2 → ℝ × E}

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- A screen frame extends by T and N to an orthonormal frame of the observer metric. -/
theorem ScreenFrame.extend (he : ScreenFrame P p θ e) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    ∃ b : Basis (Fin 4) ℝ (ℝ × E), b 0 = D.T p ∧ b 1 = P.N p θ ∧ b 2 = e 0 ∧ b 3 = e 1 ∧
      Observer.OrthoFrame (observer D p).toBilinForm b := by
  have h0 (B) : (e B).1 = 0 := ((mem_screen P hp hθ).mp (he.mem B)).1
  have hNe (B) : D.slice p (normal P p θ) (e B).2 = 0 := by
    rw [slice_symm D hp]
    exact (dx_ker P hp hθ _).mp ((mem_screen P hp hθ).mp (he.mem B)).2
  have hee (B C) : D.slice p (e B).2 (e C).2 = if B = C then 1 else 0 := by
    have h := he.ortho B C
    rwa [metric_slice D,h0 B,mul_zero,zero_mul,zero_add] at h
  let c : Fin 3 → E := Fin.cons (normal P p θ) fun B => (e B).2
  have hc (i j) : D.slice p (c i) (c j) = if i = j then 1 else 0 := by
    refine Fin.cases (Fin.cases ?_ (fun C => ?_) j) (fun B => Fin.cases ?_ (fun C => ?_) j) i
    · simpa [c] using normal_unit P hp hθ
    · simpa [c,(Fin.succ_ne_zero C).symm] using hNe C
    · simpa [c,Fin.succ_ne_zero B,slice_symm D hp (e B).2] using hNe B
    · simpa [c] using hee B C
  have hli : LinearIndependent ℝ c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h1 : D.slice p (∑ i, a i • c i) (c j) = a j := by
      rw [map_sum,sum_apply]
      simp only [map_smul,smul_apply,hc,smul_eq_mul,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [← h1,ha,map_zero]
    rfl
  let c' : Basis (Fin 3) ℝ E := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Fintype.card_fin,D.dimension])
  have hc' (i) : c' i = c i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
  have ho : Observer.OrthoFrame (D.slice p).toBilinForm c' := fun i j => by
    rw [hc',hc']
    exact hc i j
  obtain ⟨b,h1,h2,h3⟩ := adapted_frame D hp ho
  have h4 (i : Fin 3) : b i.succ = ((0:ℝ),c i) := (h2 i).trans (by rw [hc'])
  exact ⟨b,h1,h4 0,(h4 1).trans (Prod.ext (h0 0).symm rfl),
    (h4 2).trans (Prod.ext (h0 1).symm rfl),h3⟩

/-- A derivative along the section as a tensor with one more slot, zero on T and N there. -/
def alongForm (p : ℝ × M) (θ : A) (W : E →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ) :
    (ℝ × E) [×(r+1)]→L[ℝ] ℝ :=
  (W.comp ((ContinuousLinearMap.snd ℝ ℝ E).comp (P.proj p θ))).uncurryLeft

/-- The length of a derivative along the section is the square sum over a screen frame. -/
theorem size_along (he : ScreenFrame P p θ e) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
    (W : E →L[ℝ] (ℝ × E) [×r]→L[ℝ] ℝ) :
    size D p (alongForm P p θ W)^2 = ∑ B, size D p (W (e B).2)^2 := by
  obtain ⟨b,h0,h1,h2,h3,hb⟩ := he.extend P hp hθ
  have hl := P.laws hp hθ
  have hv (i : Fin 4) (I : Fin r → Fin 4) :
      alongForm P p θ W (fun k => b (Fin.cons (α := fun _ => Fin 4) i I k)) =
        W (P.proj p θ (b i)).2 fun k => b (I k) := by
    rw [alongForm,ContinuousLinearMap.uncurryLeft_apply]
    rfl
  have hT : P.proj p θ (b 0) = 0 := h0 ▸ hl.proj_T
  have hN : P.proj p θ (b 1) = 0 := h1 ▸ hl.proj_N
  have hE0 : P.proj p θ (b 2) = e 0 := by rw [h2]; exact proj_of_mem P (he.mem 0)
  have hE1 : P.proj p θ (b 3) = e 1 := by rw [h3]; exact proj_of_mem P (he.mem 1)
  rw [size_sq D hp hb,← (Fin.consEquiv fun _ : Fin (r+1) => Fin 4).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,hv]
  rw [Fin.sum_univ_four,hT,hN,hE0,hE1,Fin.sum_univ_two,size_sq D hp hb,size_sq D hp hb]
  simp

end Length

end Curvature.Optical.PhaseSlab
