import Curvature.Geometry.CurvatureVariation.Chart
import Curvature.Geometry.RicciFrames
import Curvature.Tensor.Derivative.Regular
import Curvature.Tensor.WeightedContractions.Slots

/-!
# The variation of the Levi-Civita connection

Part 2, `st:geometry:curvature-variation`. The time derivatives of the
Christoffel symbols in the compatible charts are the components of one
smooth tensor field. It is defined on the fibres by raising the first
slot of the permutation sum of `D h`, and the chart computation is the
differentiated Koszul formula. The metrics have any signature. An open
part of a manifold is included as the manifold `U : Opens M`.
-/

open Module Set Filter IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Geometry.CurvatureVariation
open Atlas Chart Tensor WeightedContractions

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {χ : OpenPartialHomeomorph M E} {p : M} {x : E}
    {J : Set ℝ} {t : ℝ} {g : ℝ → BilinearField 𝓘(ℝ,E) M} {g₀ k : BilinearField 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,E)

local instance (p : M) : FiniteDimensional ℝ (TangentSpace I₀ p) := tangent_finite I₀ p

/-- The coefficients of the metrics in a chart, as a function of time and position. -/
def local' (χ : OpenPartialHomeomorph M E) (g : ℝ → BilinearField I₀ M) (z : ℝ × E) : Form E :=
  coefficients χ (g z.1) z.2

/-- A family of smooth metrics of any signature with jointly smooth components. -/
structure Family (J : Set ℝ) (g : ℝ → BilinearField I₀ M) : Prop where
  metric : ∀ t ∈ J, SmoothMetric I₀ (g t)
  smooth : ∀ χ ∈ maximalAtlas I₀ ∞ M, ContDiffOn ℝ ∞ (local' χ g) (J ×ˢ χ.target)

/-- The time derivative of the metrics within the interval. -/
def velocity (J : Set ℝ) (g : ℝ → BilinearField I₀ M) (t : ℝ) : BilinearField I₀ M := fun p =>
  (derivWithin (fun s => (g s p : Form E)) J t : Form E)

/-- The sum `(D_i h_{aj} + D_j h_{ai} - D_a h_{ij}) / 2` in the slots `a, i, j`. -/
def lowerVariation (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g₀) (h : BilinearField I₀ M) :
    Tensor.Field E M 0 3 := fun p =>
  let D := covariantDerivative b hg (ofFormField h) p
  (1/2 : ℝ) • (permute (Equiv.swap 0 1) D + permute (finRotate 3) D - D)

/-- The tensor `A^a_{ij}` of the lemma. -/
def variationTensor (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g₀) (h : BilinearField I₀ M) :
    Tensor.Field E M 1 2 :=
  (hg.lowerSlot (0 : Fin 1) (0 : Fin 3)).symm (lowerVariation b hg h)

section Fibre

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem permuted (e : Basis ι ℝ V) (D : Tensor V 0 3) (a i j : ι) :
    components e 0 3 ((1/2 : ℝ) • (permute (Equiv.swap 0 1) D + permute (finRotate 3) D - D))
      (Fin.elim0,![a,i,j]) = (1/2 : ℝ) * (components e 0 3 D (Fin.elim0,![i,a,j]) +
        components e 0 3 D (Fin.elim0,![j,a,i]) - components e 0 3 D (Fin.elim0,![a,i,j])) := by
  have h₁ : ![a,i,j] ∘ (Equiv.swap (0 : Fin 3) 1).symm = ![i,a,j] := by
    funext l; fin_cases l <;> rfl
  have h₂ : ![a,i,j] ∘ (finRotate 3).symm = ![j,a,i] := by
    funext l; fin_cases l <;> rfl
  simp only [map_smul,map_sub,map_add,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,
    permute_components,h₁,h₂]

end Fibre

/-- The covariant derivative of a form field in a chart. -/
theorem corrected_inChart (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g₀)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hk : RegularOn b ∞ (ofFormField k) univ)
    (hx : x ∈ χ.target) (P : Fin 0 → ι) (l i j : ι) :
    inChart b χ (covariantDerivative b hg (ofFormField k)) P ![l,i,j] x =
      corrected (christoffel (coefficients χ g₀) x) (fderiv ℝ (coefficients χ k) x)
        (coefficients χ k x) (b l) (b i) (b j) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  rw [covariantDerivative_inChart hg hχ hp isOpen_univ (mem_univ p) hk]
  have hs : ContDiffOn ℝ ∞ (coefficients χ k) χ.target :=
    (smooth_entries_iff b).mp ((regularOn_ofFormField_iff b).mp hk χ hχ)
  have hd := ((hs.contDiffAt (χ.open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have he (A : Fin 2 → ι) : inChart b χ (ofFormField k) P A =ᶠ[𝓝 (χ p)]
      fun y => coefficients χ k y (b (A 0)) (b (A 1)) := by
    filter_upwards [χ.open_target.mem_nhds hx] with y hy using
      inChart_ofFormField b hχ k P A hy
  have hD (u v : E) := (hasFDerivAt_eval (hasFDerivAt_eval hd u) v).fderiv
  have e₁ (B : Form E) (u v : E) : ∑ i, b.dualBasis i u * B (b i) v = B u v := by
    conv_rhs => rw [← b.sum_repr u]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Basis.dualBasis_apply]
  have e₂ (B : Form E) (u v : E) : ∑ i, b.dualBasis i v * B u (b i) = B u v := by
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul,Basis.dualBasis_apply]
  rw [covarAt_apply,(he _).fderiv_eq (𝕜 := ℝ),hD]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.sum_univ_two,(he _).eq_of_nhds,
    Function.update_self,Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),ContinuousLinearMap.flip_apply]
  simp only [e₁,e₂,corrected,sub_add_eq_sub_sub]
  rfl

private theorem pull_deriv (D : E ≃L[ℝ] E) {B C : ℝ → Form E}
    {c : Form E} (hC : HasDerivWithinAt C c J t) (he : ∀ s u v, B s u v = C s (D u) (D v)) :
    ∃ b : Form E, HasDerivWithinAt B b J t ∧ ∀ u v, b u v = c (D u) (D v) := by
  let Φ : Form E →L[ℝ] Form E := LinearMap.toContinuousLinearMap {
    toFun := fun B => pullForm (T := E) (D : E →L[ℝ] E) B
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hB : B = fun s => Φ (C s) := by
    funext s
    ext u v
    exact he s u v
  exact ⟨Φ c,by rw [hB]; exact Φ.hasFDerivAt.comp_hasDerivWithinAt t hC,fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem eval_deriv {B : ℝ → Form E} {c : Form E} (hB : HasDerivWithinAt B c J t)
    (u v : E) : HasDerivWithinAt (fun s => B s u v) (c u v) J t := by
  simpa only [map_zero,add_zero] using (hB.clm_apply (hasDerivWithinAt_const t J u)).clm_apply
    (hasDerivWithinAt_const t J v)

theorem lower_inChart (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g₀)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hx : x ∈ χ.target) (a i j : ι) :
    let D := inChart b χ (covariantDerivative b hg (ofFormField k)) Fin.elim0
    inChart b χ (lowerVariation b hg k) Fin.elim0 ![a,i,j] x =
      (1/2 : ℝ) * (D ![i,a,j] x + D ![j,a,i] x - D ![a,i,j] x) := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  simp only [inChart_apply b hχ hp]
  exact permuted _ _ a i j

theorem lower_regular (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g₀)
    (hk : RegularOn b ∞ (ofFormField k) univ) : RegularOn b ∞ (lowerVariation b hg k) univ := by
  intro χ hχ P Q
  have hD := smooth_covariantDerivative hg isOpen_univ hk χ hχ Fin.elim0
  have hQ : Q = ![Q 0,Q 1,Q 2] := by
    funext l; fin_cases l <;> rfl
  rw [Subsingleton.elim P Fin.elim0,hQ]
  exact (contDiffOn_const.mul (((hD ![Q 1,Q 0,Q 2]).add (hD ![Q 2,Q 0,Q 1])).sub
    (hD ![Q 0,Q 1,Q 2]))).congr fun x hx => lower_inChart b hg hχ hx.1 _ _ _

/-- Raising the first slot in a chart. -/
theorem raised_inChart (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g₀)
    (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hx : x ∈ χ.target) (a i j : ι) :
    inChart b χ (variationTensor b hg k) ![a] ![i,j] x =
      ∑ c, (gram (coefficients χ g₀ x) b)⁻¹ a c *
        inChart b χ (lowerVariation b hg k) Fin.elim0 ![c,i,j] x := by
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hx
  simp only [inChart_apply b hχ hp]
  have h := raise_components (coordinateBasis hχ hp b) (hg.flat p) (hg.symm p) (0 : Fin 1)
    (0 : Fin 3) (lowerVariation b hg k p) Fin.elim0 ![i,j] a
  have e₁ : Fin.insertNth (α := fun _ => ι) (0 : Fin 1) a Fin.elim0 = ![a] := by
    funext l; fin_cases l; rfl
  have e₂ (c : ι) : Fin.insertNth (α := fun _ => ι) (0 : Fin 3) c ![i,j] = ![c,i,j] := by
    funext l; fin_cases l <;> rfl
  simp only [e₁,e₂,hg.gram_in_chart hχ hp] at h
  exact h

theorem variation_regular (b : Basis ι ℝ E) (hg : SmoothMetric I₀ g₀)
    (hk : RegularOn b ∞ (ofFormField k) univ) : RegularOn b ∞ (variationTensor b hg k) univ :=
  hg.smooth_raiseSlot b (0 : Fin 1) (0 : Fin 3) (lower_regular b hg hk)

namespace Family

variable (h : Family J g) (hJ : Interval J) (ht : t ∈ J)
include h

theorem chart (hχ : χ ∈ maximalAtlas I₀ ∞ M) : Metrics J χ.target (local' χ g) :=
  ⟨h.smooth χ hχ,fun t ht => (h.metric t ht).chart_metric hχ⟩

include hJ ht

omit [IsManifold I₀ ∞ M] in
theorem hasVelocity (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hp : p ∈ χ.source) :
    HasDerivWithinAt (F := Form E) (fun s => g s p) (velocity J g t p) J t ∧
    ∀ u v : TangentSpace I₀ p, velocity J g t p u v =
      rate J (local' χ g) (t,χ p) (differential hχ hp u) (differential hχ hp v) := by
  have hz : ((t,χ p) : ℝ × E) ∈ J ×ˢ χ.target := ⟨ht,χ.map_source hp⟩
  obtain ⟨c,hc,he⟩ := pull_deriv (E := E) (differential hχ hp)
    (hasRate' hJ (h.smooth χ hχ) hz) (B := fun s => (g s p : Form E)) fun s u v => by
      refine Eq.trans ?_ (coefficients_apply hχ hp (g s) _ _).symm
      exact congrArg₂ (fun a b => g s p a b) ((differential hχ hp).symm_apply_apply u).symm
        ((differential hχ hp).symm_apply_apply v).symm
  have e : (velocity J g t p : Form E) = c := hc.derivWithin (hJ.unique t ht)
  exact ⟨by rw [e]; exact hc,fun u v => (congrArg (fun B : Form E => B u v) e).trans (he u v)⟩

/-- The velocity is the time derivative of the metrics on every pair of vectors. -/
theorem velocity_apply (p : M) (u v : TangentSpace I₀ p) :
    HasDerivWithinAt (fun s => g s p u v) (velocity J g t p u v) J t := by
  have hd := (h.hasVelocity hJ ht (chart_mem_maximalAtlas («I» := I₀) p) (mem_chart_source E p)).1
  exact eval_deriv (E := E) hd u v

omit [IsManifold I₀ ∞ M] in
theorem velocity_chart (hχ : χ ∈ maximalAtlas I₀ ∞ M) :
    EqOn (coefficients χ (velocity J g t)) (fun y => rate J (local' χ g) (t,y)) χ.target := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  ext u v
  rw [coefficients_apply hχ hp,(h.hasVelocity hJ ht hχ hp).2]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

theorem velocity_regular (b : Basis ι ℝ E) :
    RegularOn b ∞ (ofFormField (velocity J g t)) univ := by
  refine (regularOn_ofFormField_iff b).mpr fun χ hχ => (smooth_entries_iff b).mpr ?_
  refine ContDiffOn.congr ?_ (h.velocity_chart hJ ht hχ)
  exact (rate_smooth hJ χ.open_target (h.smooth χ hχ)).comp
    (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨ht,hy⟩

/-- The components of the tensor are the time derivatives of the Christoffel symbols. -/
theorem symbols_inChart (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hx : x ∈ χ.target)
    (a i j : ι) :
    inChart b χ (variationTensor b (h.metric t ht) (velocity J g t)) ![a] ![i,j] x =
      b.repr (rate J (symbols (local' χ g)) (t,x) (b i) (b j)) a := by
  letI := FiniteDimensional.complete ℝ E
  have hz : ((t,x) : ℝ × E) ∈ J ×ˢ χ.target := ⟨ht,hx⟩
  have hv := h.velocity_chart hJ ht hχ
  have hD : fderiv ℝ (coefficients χ (velocity J g t)) x = space (rate J (local' χ g)) (t,x) :=
    (hv.eventuallyEq_of_mem (χ.open_target.mem_nhds hx)).fderiv_eq
  have hr := h.velocity_regular hJ ht b
  rw [raised_inChart b _ hχ hx,((h.metric t ht).chart_metric hχ).coord_inverse_gram hx b]
  refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
  rw [lower_inChart b _ hχ hx,corrected_inChart b _ hχ hr hx,corrected_inChart b _ hχ hr hx,
    corrected_inChart b _ hχ hr hx,hD,hv hx]
  exact ((h.chart hχ).variation' hJ hz (b i) (b j) (b c)).symm

/-- The coefficients of the connection have these time derivatives within the interval. -/
theorem hasSymbols (b : Basis ι ℝ E) (hχ : χ ∈ maximalAtlas I₀ ∞ M) (hx : x ∈ χ.target)
    (a i j : ι) :
    HasDerivWithinAt (fun s => b.repr (christoffel (coefficients χ (g s)) x (b i) (b j)) a)
      (inChart b χ (variationTensor b (h.metric t ht) (velocity J g t)) ![a] ![i,j] x) J t := by
  letI := FiniteDimensional.complete ℝ E
  rw [h.symbols_inChart hJ ht b hχ hx]
  have hd := hasRate' hJ ((h.chart hχ).symbols_smooth hJ) (z := (t,x)) ⟨ht,hx⟩
  have h' := (hd.clm_apply (hasDerivWithinAt_const t J (b i))).clm_apply
    (hasDerivWithinAt_const t J (b j))
  simp only [map_zero,add_zero] at h'
  exact (b.coord a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h'

end Family

/-- Lemma `st:geometry:curvature-variation`. The form `h` is the time derivative
of the metrics at zero and `D` is the connection of the metric at zero. -/
theorem curvature_variation (hJ : IsOpen J) (hc : J.OrdConnected) (h0 : (0:ℝ) ∈ J)
    (hg : Family J g) (b : Basis ι ℝ E) :
    ∃ (h : BilinearField I₀ M) (A : Tensor.Field E M 1 2),
      (∀ p u v, HasDerivAt (fun t => g t p u v) (h p u v) 0) ∧
      RegularOn b ∞ (ofFormField h) univ ∧ RegularOn b ∞ A univ ∧
      ∀ χ ∈ maximalAtlas I₀ ∞ M, ∀ x ∈ χ.target, ∀ a i j,
        let D := inChart b χ (covariantDerivative b (hg.metric 0 h0) (ofFormField h)) Fin.elim0
        HasDerivAt (fun t => b.repr (christoffel (coefficients χ (g t)) x (b i) (b j)) a)
          (inChart b χ A ![a] ![i,j] x) 0 ∧
        inChart b χ A ![a] ![i,j] x = inChart b χ A ![a] ![j,i] x ∧
        inChart b χ A ![a] ![i,j] x = (1/2 : ℝ) * ∑ c, (gram (coefficients χ (g 0) x) b)⁻¹ a c *
          (D ![i,c,j] x + D ![j,c,i] x - D ![c,i,j] x) := by
  have hi : Interval J := .open hJ hc ⟨0,h0⟩
  have hn := hJ.mem_nhds h0
  have hr := hg.velocity_regular hi h0 b
  refine ⟨velocity J g 0,variationTensor b (hg.metric 0 h0) (velocity J g 0),
    fun p u v => (hg.velocity_apply hi h0 p u v).hasDerivAt hn,hr,
    variation_regular b _ hr,fun χ hχ x hx a i j => ?_⟩
  have hd (i j : ι) := (hg.hasSymbols hi h0 b hχ hx a i j).hasDerivAt hn
  refine ⟨hd i j,(hd i j).unique ((hd j i).congr_of_eventuallyEq ?_),?_⟩
  · filter_upwards [hn] with t ht
    rw [((hg.metric t ht).chart_metric hχ).christoffel_symm hx]
  · rw [raised_inChart b _ hχ hx,Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lower_inChart b _ hχ hx]
    ring

end Curvature.Geometry.CurvatureVariation
