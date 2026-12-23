import Curvature.Optical.AngularGeometry.SlabChange

/-!
# Functions of finite regularity on a closed slab

Functions, joint regularity with the angle and first two derivatives of `st:fm064-1:slab-calculus`.
In a product chart a function on `J × Σ` is considered on `K = J × O`, with the real Fréchet
derivative within K. The slab has positive time length, so that these derivatives are unique, and
they are local, one sided at the caps and restrictions of the derivatives of any extension.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SlabCalculus

open AngularGeometry AngularGeometry.NormalSlab
open Slab (side coord change)

variable {J : Time.Domain} {E M F G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]

/-- The image `K = J × O` of a product chart. -/
def region (J : Time.Domain) (χ : OpenPartialHomeomorph M E) : Set (ℝ × E) :=
  J.carrier ×ˢ χ.target

/-- A function on `J × Σ` is `Cᵐ` on the slab if it is `Cᵐ` within K in every chart. -/
def Regular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (J : Time.Domain) (m : ℕ) (v : ℝ × M → F) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ContDiffOn ℝ m (coord χ v) (region J χ)

/-- Joint `Cᵐ` regularity in the point and the angle. -/
def JointRegular (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [ChartedSpace G A] (J : Time.Domain) (m : ℕ)
    (w : ℝ × M × A → F) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, ∀ ξ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A,
    ContDiffOn ℝ m (fun z : (ℝ × E) × G => w (z.1.1,χ.symm z.1.2,ξ.symm z.2))
      (region J χ ×ˢ ξ.target)

/-- The differential within K, with `∂_a v = first v [e_a]`. -/
def first (J : Time.Domain) (χ : OpenPartialHomeomorph M E) (v : ℝ × M → F) (z : ℝ × E) :
    (ℝ × E) →L[ℝ] F := fderivWithin ℝ (coord χ v) (region J χ) z

/-- The second derivative within K, with `∂_b∂_a v = second v [e_b][e_a]`. -/
def second (J : Time.Domain) (χ : OpenPartialHomeomorph M E) (v : ℝ × M → F) (z : ℝ × E) :
    (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] F := fderivWithin ℝ (first J χ v) (region J χ) z

variable {χ ξ : OpenPartialHomeomorph M E} {v w : ℝ × M → F} {m : ℕ} {z : ℝ × E}

section Region

omit [ChartedSpace E M]

theorem region_unique : UniqueDiffOn ℝ (region J χ) :=
  (Time.uniqueDiff J.connected (nontrivial J)).prod χ.open_target.uniqueDiffOn

omit [ChartedSpace G A] in
theorem joint_unique (η : OpenPartialHomeomorph A G) :
    UniqueDiffOn ℝ (region J χ ×ˢ η.target) := region_unique.prod η.open_target.uniqueDiffOn

omit [NormedSpace ℝ E] in
theorem region_eq : region J χ = side J.carrier E ∩ univ ×ˢ χ.target := by
  rw [side,prod_inter_prod,inter_univ,univ_inter]
  rfl

/-- The derivative within K is the derivative within `J × E`. -/
theorem fderivWithin_region {f : ℝ × E → F} (hz : z ∈ region J χ) :
    fderivWithin ℝ f (region J χ) z = fderivWithin ℝ f (side J.carrier E) z := by
  rw [region_eq]
  exact fderivWithin_inter ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _,hz.2⟩)

/-- Extensions agreeing on K have the same regularity and the same derivatives within K. -/
theorem extension {f g : ℝ × E → F} (h : EqOn f g (region J χ)) :
    (ContDiffOn ℝ m f (region J χ) ↔ ContDiffOn ℝ m g (region J χ)) ∧
      ∀ j : ℕ, EqOn (iteratedFDerivWithin ℝ j f (region J χ))
        (iteratedFDerivWithin ℝ j g (region J χ)) (region J χ) :=
  ⟨⟨fun hf => hf.congr h.symm,fun hg => hg.congr h⟩,
    fun j _ hz => iteratedFDerivWithin_congr h hz j⟩

/-- Derivatives within K of every order are local. -/
theorem derivative_local {f : ℝ × E → F} {U : Set (ℝ × E)} (hU : IsOpen U) (hz : z ∈ U) (j : ℕ) :
    iteratedFDerivWithin ℝ j f (region J χ ∩ U) z = iteratedFDerivWithin ℝ j f (region J χ) z :=
  iteratedFDerivWithin_inter_open hU hz

/-- On ambient open sets they are the ordinary derivatives. -/
theorem derivative_open {f : ℝ × E → F} {U : Set (ℝ × E)} (hU : IsOpen U) (hs : U ⊆ region J χ)
    (hz : z ∈ U) (j : ℕ) :
    iteratedFDerivWithin ℝ j f (region J χ) z = iteratedFDeriv ℝ j f z := by
  rw [← derivative_local hU hz,inter_eq_right.mpr hs]
  exact iteratedFDerivWithin_of_isOpen j hU hz

/-- The derivatives of a local extension restrict to those within K. -/
theorem derivative_extension {f g : ℝ × E → F} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ m g U) (he : EqOn g f (region J χ ∩ U)) (hz : z ∈ region J χ ∩ U)
    {j : ℕ} (hj : j ≤ m) :
    iteratedFDerivWithin ℝ j f (region J χ) z = iteratedFDeriv ℝ j g z := by
  rw [← derivative_local hU hz.2,← iteratedFDerivWithin_congr he hz]
  exact iteratedFDerivWithin_eq_iteratedFDeriv (region_unique.inter hU)
    ((hg.contDiffAt (hU.mem_nhds hz.2)).of_le (by exact_mod_cast hj)) hz

/-- The time derivative within K is the limit of the difference quotients in J, one sided at the
caps. -/
theorem time_quotient {f : ℝ × E → F} (hf : DifferentiableWithinAt ℝ f (region J χ) z)
    (hz : z ∈ region J χ) : HasDerivWithinAt (fun s => f (s,z.2))
      (fderivWithin ℝ f (region J χ) z (1,0)) J.carrier z.1 := by
  have hs : HasDerivWithinAt (fun s : ℝ => (s,z.2)) ((1:ℝ),(0:E)) J.carrier z.1 :=
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)).hasDerivWithinAt
  exact HasFDerivWithinAt.comp_hasDerivWithinAt (t := region J χ) z.1 hf.hasFDerivWithinAt hs
    fun s hs => ⟨hs,hz.2⟩

end Region

section Functions

/-- The class `Cᵐ` depends only on the values in the slab. -/
theorem Regular.congr (h : EqOn v w (J.carrier ×ˢ univ)) (hv : Regular E J m v) : Regular E J m w :=
  fun χ hχ => (hv χ hχ).congr fun z hz => (h (x := (z.1,χ.symm z.2)) ⟨hz.1,mem_univ _⟩).symm

theorem Regular.of_le {k : ℕ} (hv : Regular E J m v) (hk : k ≤ m) : Regular E J k v :=
  fun χ hχ => (hv χ hχ).of_le (by exact_mod_cast hk)

theorem JointRegular.of_le {k : ℕ} {w : ℝ × M × A → F} (hw : JointRegular E G J m w) (hk : k ≤ m) :
    JointRegular E G J k w := fun χ hχ ξ hξ => (hw χ hχ ξ hξ).of_le (by exact_mod_cast hk)

/-- Every restriction of a function with smooth local extensions is of class `Cᵐ`. -/
theorem Regular.of_smooth (hv : Slab.SmoothParam E J.carrier v) (m : ℕ) : Regular E J m v := by
  intro χ hχ z hz
  have h := hv χ hχ z.1 hz.1 _ (χ.map_target hz.2)
  rw [χ.right_inv hz.2] at h
  exact ((h.regular ⟨hz.1,mem_univ _⟩).of_le (by exact_mod_cast le_top)).mono fun w hw =>
    ⟨hw.1,mem_univ _⟩

/-- Joint regularity at a fixed angle. -/
theorem JointRegular.angle [IsManifold 𝓘(ℝ,G) ∞ A] {w : ℝ × M × A → F} (hw : JointRegular E G J m w)
    (θ : A) : Regular E J m fun p => w (p.1,p.2,θ) := by
  intro χ hχ
  have h := (hw χ hχ (chartAt G θ) (chart_mem_maximalAtlas θ)).comp
    (contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ m
      (fun z : ℝ × E => (z,chartAt G θ θ)) (region J χ))
    fun z hz => ⟨hz,mem_chart_target G θ⟩
  refine h.congr fun z hz => ?_
  exact congrArg (fun a => w (z.1,χ.symm z.2,a))
    ((chartAt G θ).left_inv (mem_chart_source G θ)).symm

/-- Regularity in space at a fixed time. -/
theorem Regular.space (hv : Regular E J m v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {t : ℝ}
    (ht : t ∈ J.carrier) : ContDiffOn ℝ m (fun y => v (t,χ.symm y)) χ.target :=
  (hv χ hχ).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht,hy⟩

/-- Regularity in time at a fixed point. -/
theorem Regular.time [IsManifold 𝓘(ℝ,E) ∞ M] (hv : Regular E J m v) (x : M) :
    ContDiffOn ℝ m (fun t => v (t,x)) J.carrier := by
  have h := (hv (chartAt E x) (chart_mem_maximalAtlas x)).comp
    (contDiffOn_id.prodMk contDiffOn_const : ContDiffOn ℝ m
      (fun t : ℝ => (t,chartAt E x x)) J.carrier) fun t ht => ⟨ht,mem_chart_target E x⟩
  refine h.congr fun t _ => ?_
  exact congrArg (fun y => v (t,y)) ((chartAt E x).left_inv (mem_chart_source E x)).symm

/-- One chart near every point suffices for the class `Cᵐ`. -/
theorem regular_iff [IsManifold 𝓘(ℝ,E) ∞ M] : Regular E J m v ↔ ∀ t ∈ J.carrier, ∀ x : M,
    ∃ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M, x ∈ χ.source ∧
      ContDiffWithinAt ℝ m (coord χ v) (side J.carrier E) (t,χ x) := by
  constructor
  · intro h t ht x
    refine ⟨chartAt E x,chart_mem_maximalAtlas x,mem_chart_source E x,?_⟩
    have hc := h _ (chart_mem_maximalAtlas x) (t,chartAt E x x) ⟨ht,mem_chart_target E x⟩
    rw [region_eq] at hc
    exact (contDiffWithinAt_inter ((isOpen_univ.prod (chartAt E x).open_target).mem_nhds
      ⟨mem_univ _,mem_chart_target E x⟩)).mp hc
  · intro h χ hχ z hz
    obtain ⟨ξ,hξ,hx,hd⟩ := h z.1 hz.1 (χ.symm z.2)
    have hU := (isOpen_univ (X := ℝ)).prod (χ.isOpen_inter_preimage_symm ξ.open_source)
    have hzU := hU.mem_nhds (show z ∈ univ ×ˢ (χ.target ∩ χ.symm ⁻¹' ξ.source) from
      ⟨mem_univ _,hz.2,hx⟩)
    have hc : ContDiffWithinAt ℝ m (change χ ξ) (side J.carrier E) z :=
      (((Slab.change_smooth hχ hξ).contDiffAt hzU).of_le
        (by exact_mod_cast le_top)).contDiffWithinAt
    have h' := ContDiffWithinAt.comp (g := coord ξ v) z hd hc (Slab.change_maps J.carrier χ ξ)
    refine (h'.congr_of_eventuallyEq_of_mem ?_ ⟨hz.1,mem_univ _⟩).mono fun w hw =>
      ⟨hw.1,mem_univ _⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hzU] with w hw
    exact congrArg (fun x => v (w.1,x)) (ξ.left_inv hw.2.2).symm

end Functions

section Second

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- For a `C²` function the function and its differential are differentiable within K, and the
second derivative is continuous. -/
theorem Regular.two (hv : Regular E J 2 v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    DifferentiableOn ℝ (coord χ v) (region J χ) ∧ DifferentiableOn ℝ (first J χ v) (region J χ) ∧
      ContDiffOn ℝ 1 (first J χ v) (region J χ) ∧ ContinuousOn (second J χ v) (region J χ) := by
  have h : ContDiffOn ℝ (1+1) (coord χ v) (region J χ) := by
    rw [one_add_one_eq_two]
    exact hv χ hχ
  have h₁ := (contDiffOn_succ_iff_fderivWithin region_unique).mp h
  have h₂ := (contDiffOn_succ_iff_fderivWithin (n := 0) region_unique).mp
    (by rw [zero_add]; exact h₁.2.2)
  exact ⟨h₁.1,h₂.1,h₁.2.2,h₂.2.2.continuousOn⟩

/-- The first and second partial derivatives of a `C²` function are continuous on K. -/
theorem Regular.partials (hv : Regular E J 2 v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (a b : ℝ × E) : ContinuousOn (fun z => first J χ v z a) (region J χ) ∧
      ContinuousOn (fun z => second J χ v z a b) (region J χ) :=
  have h := hv.two hχ
  ⟨h.2.2.1.continuousOn.clm_apply continuousOn_const,
    (h.2.2.2.clm_apply continuousOn_const).clm_apply continuousOn_const⟩

/-- The derivative of the function `∂_b v` in the direction a is `∂_a∂_b v`. -/
theorem Regular.partial_partial (hv : Regular E J 2 v) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hz : z ∈ region J χ) (a b : ℝ × E) :
    fderivWithin ℝ (fun z => first J χ v z b) (region J χ) z a = second J χ v z a b := by
  have h := ((hv.two hχ).2.1 z hz).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const b z (region J χ))
  rw [h.fderivWithin (region_unique z hz)]
  simp [second]

/-- A `C²` function and its differential are differentiable within the set. -/
theorem twice {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {U : Set X} {r : X → Y} (hU : UniqueDiffOn ℝ U) (hr : ContDiffOn ℝ 2 r U) :
    DifferentiableOn ℝ r U ∧ DifferentiableOn ℝ (fderivWithin ℝ r U) U := by
  rw [← one_add_one_eq_two] at hr
  have h := (contDiffOn_succ_iff_fderivWithin hU).mp hr
  exact ⟨h.1,h.2.2.differentiableOn one_ne_zero⟩

/-- The second derivative of a composition within sets. -/
theorem second_comp {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {U₁ : Set F₁} {U₂ : Set F₂} {q : F₁ → F₂} {f : F₂ → F₃} (h₁ : UniqueDiffOn ℝ U₁)
    (h₂ : UniqueDiffOn ℝ U₂) (hq : ContDiffOn ℝ 2 q U₁) (hf : ContDiffOn ℝ 2 f U₂)
    (hm : MapsTo q U₁ U₂) {x : F₁} (hx : x ∈ U₁) (a b : F₁) :
    fderivWithin ℝ (fderivWithin ℝ (f ∘ q) U₁) U₁ x a b =
      fderivWithin ℝ (fderivWithin ℝ f U₂) U₂ (q x) (fderivWithin ℝ q U₁ x a)
        (fderivWithin ℝ q U₁ x b) +
      fderivWithin ℝ f U₂ (q x) (fderivWithin ℝ (fderivWithin ℝ q U₁) U₁ x a b) := by
  obtain ⟨dq,dq'⟩ := twice h₁ hq
  obtain ⟨df,df'⟩ := twice h₂ hf
  have he : EqOn (fderivWithin ℝ (f ∘ q) U₁)
      (fun y => (fderivWithin ℝ f U₂ (q y)).comp (fderivWithin ℝ q U₁ y)) U₁ := fun y hy =>
    fderivWithin_comp y (df _ (hm hy)) (dq y hy) hm (h₁ y hy)
  have hc := ((df' _ (hm hx)).hasFDerivWithinAt.comp x (dq x hx).hasFDerivWithinAt hm).clm_comp
    (dq' x hx).hasFDerivWithinAt
  rw [fderivWithin_congr he (he hx)]
  have hd := hc.fderivWithin (h₁ x hx)
  change fderivWithin ℝ (fun y => (fderivWithin ℝ f U₂ (q y)).comp (fderivWithin ℝ q U₁ y)) U₁ x =
    _ at hd
  rw [hd]
  simp [add_comm]

/-- Continuous linear maps, such as the real and imaginary part, commute with both derivatives. -/
theorem Regular.linear (P : F →L[ℝ] F') (hv : Regular E J 2 v)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hz : z ∈ region J χ) (a b : ℝ × E) :
    first J χ (fun p => P (v p)) z a = P (first J χ v z a) ∧
      second J χ (fun p => P (v p)) z a b = P (second J χ v z a b) := by
  have h := hv.two hχ
  have h₁ {y : ℝ × E} (hy : y ∈ region J χ) :
      first J χ (fun p => P (v p)) y = P.comp (first J χ v y) :=
    (P.hasFDerivAt.comp_hasFDerivWithinAt y (h.1 y hy).hasFDerivWithinAt).fderivWithin
      (region_unique y hy)
  refine ⟨by rw [h₁ hz]; rfl,?_⟩
  have h₂ : HasFDerivWithinAt (fun y => P.comp (first J χ v y))
      ((ContinuousLinearMap.compL ℝ (ℝ × E) F F' P).comp (second J χ v z)) (region J χ) z :=
    (ContinuousLinearMap.compL ℝ (ℝ × E) F F' P).hasFDerivAt.comp_hasFDerivWithinAt z
      (h.2.1 z hz).hasFDerivWithinAt
  rw [second,fderivWithin_congr (fun y hy => h₁ hy) (h₁ hz),h₂.fderivWithin (region_unique z hz)]
  rfl

theorem Regular.postcomp (P : F →L[ℝ] F') (hv : Regular E J m v) :
    Regular E J m fun p => P (v p) := fun χ hχ => P.contDiff.comp_contDiffOn (hv χ hχ)

end Second
end Curvature.Optical.SlabCalculus
