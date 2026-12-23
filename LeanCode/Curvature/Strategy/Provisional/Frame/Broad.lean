import Curvature.Optical.Bootstrap.Frame.Presentation
import Curvature.Strategy.Provisional.CapEnergy
import Curvature.Strategy.Provisional.Frame.Energies

/-!
# Broad-face data of a graph face

For Lemma `st:fd152-2:frame`. The hypotheses of the lemma on the prefix verify the record
`st:fm096-1:broad-face` on every graph face, with `Λ_f = max(D,2)` and the constant
`K₀ = 1 + C_ℓ + √(2D)C_o + C'`, where C' bounds the initial row of the root frame. The projected
derivative of the lapse is bounded by the ambient one. No bound of the smooth background enters.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Optical
open Optical.Bootstrap (Root.frame Root.plane Root.initial_bound Root.ortho Root.smooth ratio)
open Optical.NormalData (Event Sign)
open Sharp.Frame (Basis₂ frameLength)
open Sobolev (classicalGradient)
open Tensor (oneFormEquiv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

/-! ### One-forms and initial frames on a plane -/

/-- The length of a one-form is its norm as a functional. -/
theorem one_length_le {K : ℝ} (P : Comparable K) (y : R₂) {U : Tensor R₂ 0 1} {a : ℝ}
    (h : ∀ v, |oneFormEquiv R₂ U v| ≤ a * √(P.g y v v)) :
    Tensor.metricNorm (P.riemannian.flat y) U ≤ a := by
  let e := Root.frame P y
  have he (i j) : P.g y (e i) (e j) = if i = j then 1 else 0 := Root.ortho P y i j
  have hc (w : Fin 1 → Fin 2) (I : Fin 0 → Fin 2) :
      Tensor.components e 0 1 U (I,w) = oneFormEquiv R₂ U (e (w 0)) := by
    rw [← form_components e U I w]
    exact (Tensor.covariant_apply _ Fin.elim0 _).trans (value_one U (e ∘ w))
  let N : ℝ := ∑ i, oneFormEquiv R₂ U (e i) ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : Tensor.metricNorm (P.riemannian.flat y) U = √N := by
    rw [Tensor.metricNorm_ortho (L := P.riemannian.flat y) he,EuclideanSpace.norm_eq,
      Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
    refine congrArg Real.sqrt ?_
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun w => ?_
    refine (congrArg (fun x : ℝ => ‖x‖^2) (hc w Fin.elim0)).trans ?_
    rw [Real.norm_eq_abs,sq_abs]
    rfl
  let v := ∑ i, oneFormEquiv R₂ U (e i) • e i
  have h₁ : oneFormEquiv R₂ U v = N := by
    simp only [v,N,map_sum,map_smul,smul_eq_mul,sq]
  have h₂ : P.g y v v = N := by
    simp only [v,N,Fin.sum_univ_two,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,he]
    simp
    ring
  have h₃ := h v
  rw [h₁,h₂,abs_of_nonneg hN] at h₃
  rw [hn]
  rcases (Real.sqrt_nonneg N).eq_or_lt with hz | hz
  · rw [← hz]
    have h₄ := h (e 0)
    rw [he] at h₄
    simpa using (abs_nonneg _).trans h₄
  · refine le_of_mul_le_mul_right ?_ hz
    rwa [Real.mul_self_sqrt hN]

/-- The initial row of the chart for the root frame depends on the cap metric only. -/
theorem initialSize_eq {K K' : ℝ} (A : BroadFace.Chart S K Space Space) (Q : Comparable K')
    (hg : (A.P 0).g = Q.g) : A.initialSize (Root.frame Q) =
      eLpNorm (fun y => Q.matrix y - 1) ⊤ volume + eLpNorm (classicalGradient Q.matrix) 2 volume +
        eLpNorm (fun y => (Root.plane Q).frame y - 1) ⊤ volume +
          (eLpNorm (frameLength Q (Root.frame Q)) 2 Q.μ +
            eLpNorm (frameLength Q (Root.frame Q)) 4 Q.μ) := by
  unfold BroadFace.Chart.initialSize BroadFace.Chart.initialGradient BroadFace.Chart.area
  generalize A.P 0 = P at hg
  rcases P with ⟨_,g,_,_,_⟩
  rcases Q with ⟨_,g',_,_,_⟩
  change g = g' at hg
  subst g'
  rfl

theorem root_change {K K' : ℝ} (P : Comparable K) (Q : Comparable K') (hg : P.g = Q.g) :
    Root.frame P = Root.frame Q := by
  rcases P with ⟨_,g,_,_,_⟩
  rcases Q with ⟨_,g',_,_,_⟩
  change g = g' at hg
  subst g'
  rfl

/-! ### The hypotheses of the lemma -/

namespace PrefixLabels

/-- The hypotheses of `st:fd152-2:frame` on a prefix with labels: comparison D, cap bounds with
`(a,C)`, ordinary bounds with `C_o`, the pointwise bound `|∇n| ≤ C_ℓη` and the first broad row with
the size r, for the sizes `a ≤ η ≤ 1`, `η > 0` and `0 ≤ r ≤ 1`. -/
structure FrameInputs (L : PrefixLabels h o) (p : Profiles) (D C C_o C_ℓ a η r : ℝ) : Prop where
  size : η ∈ Ioc 0 1
  input : a ≤ η
  ray : r ∈ Icc 0 1
  one : 1 ≤ C_ℓ
  comparison : L.Comparison D
  cap : CapBounds L.toLabelCharts p a C
  ordinary : OrdinaryBounds L C_o η
  lapse : ∀ t, ∀ ht : t ∈ Icc 0 S, ∀ x : Space,
    (T.slab.riemannian t ht).differentialNorm (fun y => T.slab.n (t,y)) x ≤ C_ℓ * η
  rays : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), rayRow T σ θ c S ≤ ENNReal.ofReal r

/-- The constant K₀ of the broad-face data. -/
def frameCost (D C C_o C_ℓ : ℝ) : ℝ :=
  1 + C_ℓ + √(2*D) * C_o + Bootstrap.initialCost (max D C)

theorem initialCost_nonneg {K : ℝ} (hK : 1 ≤ K) : 0 ≤ Bootstrap.initialCost K := by
  have hp := zero_lt_one.trans_le hK
  have hs := Sharp.PlaneSobolev.C_pos Sharp.PlaneSobolev.half_range
  rw [Bootstrap.initialCost,Bootstrap.Root.twoCost,Bootstrap.Root.fourCost]
  positivity

theorem frameCost_bounds {C C_o C_ℓ : ℝ} (hD : 1 ≤ D) (ho : 1 ≤ C_o) (hℓ : 1 ≤ C_ℓ) :
    1 ≤ frameCost D C C_o C_ℓ ∧ C_ℓ ≤ frameCost D C C_o C_ℓ ∧
      √(2*D) * C_o ≤ frameCost D C C_o C_ℓ ∧
        Bootstrap.initialCost (max D C) ≤ frameCost D C C_o C_ℓ := by
  have h₁ := initialCost_nonneg (hD.trans (le_max_left D C))
  have h₂ : 0 ≤ √(2*D) * C_o := by positivity
  unfold frameCost
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The projected derivative of the lapse is bounded by the ambient one. -/
theorem lapse_length {b : ℝ} (hb : ∀ t, ∀ ht : t ∈ Icc 0 S, ∀ x : Space,
    (T.slab.riemannian t ht).differentialNorm (fun y => T.slab.n (t,y)) x ≤ b)
    {K : ℝ} (hD : D ≤ K) (hK : 2 ≤ K) {z : ℝ × R₂} (hz : z ∈ 𝓧) :
    (L.chartOf H σ θ c hD hK).length (BroadFace.Chart.dP (L.chartOf H σ θ c hD hK).n) z ≤ b := by
  obtain ⟨t,y⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  let x : R₂ → Space := fun y => (L.graphChart σ θ).X (t,(c,y))
  refine one_length_le _ y fun v => ?_
  rw [BroadFace.Chart.dP_apply]
  let w := fderiv ℝ (fun q => (L.graphChart σ θ).X (t,q)) (c,y) (0,v)
  have hx : HasFDerivAt x ((fderiv ℝ (fun q => (L.graphChart σ θ).X (t,q)) (c,y)).comp
      (.inr ℝ ℝ R₂)) y :=
    ((((L.graphChart σ θ).smooth.spatial ht).differentiable (by simp)
      (c,y)).hasFDerivAt).comp y (hasFDerivAt_prodMk_right c y)
  have hn : DifferentiableAt ℝ (fun x => T.slab.n (t,x)) (x y) :=
    ((slab_lapse_smooth T).spatial ht).differentiable (by simp) (x y)
  have h₁ : fderiv ℝ (fun y => (L.chartOf H σ θ c hD hK).n (t,y)) y v =
      fderiv ℝ (fun x => T.slab.n (t,x)) (x y) w :=
    DFunLike.congr_fun (hn.hasFDerivAt.comp y hx).fderiv v
  have h₂ : ((L.chartOf H σ θ c hD hK).P t).g y v v = T.slab.h t (x y) w w := by
    rw [(L.chartOf H σ θ c hD hK).P_g ht]
    exact (L.branch_metric H σ θ c hz v v).trans ((L.graphChart σ θ).metric_apply _ _ _)
  change |fderiv ℝ (fun y => (L.chartOf H σ θ c hD hK).n (t,y)) y v| ≤ _
  rw [h₁,h₂]
  have h₃ := DivCurl.differential_bound (T.slab.riemannian t ht) (fun x => T.slab.n (t,x)) (x y) w
  rw [mvfderiv,mfderiv_eq_fderiv] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right (hb t ht _) (Real.sqrt_nonneg _))

namespace FrameInputs

variable {L} {p : Profiles} {C C_o C_ℓ a η r : ℝ} (I : L.FrameInputs p D C C_o C_ℓ a η r)

/-- The graph chart with the constant `Λ_f = max(D,2)`. -/
def chart : BroadFace.Chart S (ratio D) Space Space :=
  L.chartOf I.comparison σ θ c (Bootstrap.le_ratio D) (Bootstrap.two_le_ratio D)

include I

theorem broad_ordinary : (I.chart σ θ c).ordinary (I.chart σ θ c).χ +
    (I.chart σ θ c).ordinary (I.chart σ θ c).zeta +
      (I.chart σ θ c).ordinary (I.chart σ θ c).kappaBar ≤
        ENNReal.ofReal (√(2*D) * C_o * η) := by
  have hD := Bootstrap.le_ratio D
  have hK := Bootstrap.two_le_ratio D
  have hθ := mem_univ θ
  have h₁ : (I.chart σ θ c).ordinary (I.chart σ θ c).χ ≤
      ENNReal.ofReal √(2*D) * faceEnergy T σ θ c S (chiField T σ θ) :=
    (chart_ordinary_congr _ fun z hz => L.chi_eq I.comparison σ θ c hz).trans_le
      (L.chartOf_ordinary I.comparison σ θ c hD hK
        (FixedFace.screen_tensor (FixedFace.chi_field (T.phase σ)) hθ))
  have h₂ : (I.chart σ θ c).ordinary (I.chart σ θ c).zeta ≤
      ENNReal.ofReal √(2*D) * faceEnergy T σ θ c S (zetaField T σ θ) :=
    (chart_ordinary_congr _ fun z hz => L.zeta_eq I.comparison σ θ c hz).trans_le
      (L.chartOf_ordinary I.comparison σ θ c hD hK
        (FixedFace.screen_tensor (FixedFace.zeta_field (T.phase σ)) hθ))
  have h₃ : (I.chart σ θ c).ordinary (I.chart σ θ c).kappaBar ≤
      ENNReal.ofReal √(2*D) * faceEnergy T σ θ c S (kappaBarField T σ θ) :=
    (chart_ordinary_congr _ fun z hz => L.kappaBar_eq I.comparison σ θ c hz).trans_le
      (L.chartOf_ordinary I.comparison σ θ c hD hK
        (FixedFace.screen_tensor (FixedFace.kappaBar_field (T.phase σ)) hθ))
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  rw [← mul_add,← mul_add,mul_assoc,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine mul_le_mul_right (le_trans ?_ (I.ordinary.energies σ θ c)) _
  unfold sevenEnergies
  have hs (x z k b d n q : ℝ≥0∞) : x + z + b ≤ x + z + k + b + d + n + q := by
    refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
    exact add_le_add le_self_add le_rfl
  exact hs _ _ _ _ _ _ _

theorem broad_initial : (I.chart σ θ c).initialSize
    (Root.frame ((L.branch I.comparison σ θ).P₀ c)) ≤
      ENNReal.ofReal (Bootstrap.initialCost (max D C) * η) := by
  have hK : 1 ≤ max D C := I.comparison.one.trans (le_max_left _ _)
  have hq : (L.graphChart σ θ).Comparison (max D C) := fun t ht q v =>
    ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le I.comparison.one)
      (le_max_left _ _)) (by positivity)).trans (I.comparison.graph σ θ t ht q v).1,
      (I.comparison.graph σ θ t ht q v).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  let Q := (L.graphChart σ θ).capPlane hK hq c
  have hz (y : R₂) : ((0:ℝ),y) ∈ 𝓧 := ⟨zero_time T,mem_univ _⟩
  have hm (y v w) : ((L.branch I.comparison σ θ).geometry c).γ (0,y) v w = Q.g y v w :=
    L.branch_metric I.comparison σ θ c (hz y) v w
  have h₁ : ((I.chart σ θ c).P 0).g = Q.g := by
    funext y
    refine ((I.chart σ θ c).P_g (zero_time T) y).trans ?_
    exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => hm y v w
  have h₂ : ((L.branch I.comparison σ θ).P₀ c).g = Q.g :=
    funext fun y => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => hm y v w
  rw [root_change _ Q h₂,initialSize_eq _ Q h₁]
  have h₃ := (I.cap.rows σ θ c Q ((L.graphChart σ θ).capPlane_matrix hK hq c)).graph
  refine Root.initial_bound Q ⟨I.size.1.le,I.size.2⟩ (h₃.trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul (le_max_right _ _) I.input I.cap.nonneg (zero_le_one.trans hK)

/-- The broad-face data of the graph face of level c. The initial frame is `γ_g(0)^{-1/2}∂_y`. -/
def broad : BroadFace S η r (frameCost D C C_o C_ℓ) (ratio D) Space Space where
  toChart := I.chart σ θ c
  size := I.size
  ray_size := I.ray
  one_le_K₀ := (frameCost_bounds I.comparison.one I.ordinary.one I.one).1
  lapse_bound := by
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound ((strip_ae S).mono fun z hz => ?_)
    refine (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le ?_
    exact (L.lapse_length I.comparison σ θ c I.lapse _ _ hz).trans (mul_le_mul_of_nonneg_right
      (frameCost_bounds I.comparison.one I.ordinary.one I.one).2.1 I.size.1.le)
  ray := by
    refine (chart_rays_congr _ fun z hz => L.chi_eq I.comparison σ θ c hz).trans_le ?_
    refine (L.chartOf_rays I.comparison σ θ c _ _ (chiField T σ θ)).trans ?_
    exact (le_self_add.trans (le_self_add.trans le_self_add)).trans (I.rays σ θ c)
  ordinary_bound := (I.broad_ordinary σ θ c).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (frameCost_bounds I.comparison.one I.ordinary.one I.one).2.2.1
      I.size.1.le))
  e := Root.frame ((L.branch I.comparison σ θ).P₀ c)
  smooth := Root.smooth _
  ortho y i j := by
    have h₁ : ((I.chart σ θ c).P 0).g = ((L.branch I.comparison σ θ).P₀ c).g :=
      funext fun y => (I.chart σ θ c).P_g (zero_time T) y
    rw [h₁]
    exact Root.ortho _ y i j
  oriented := L.branch_oriented I.comparison σ θ c
  initial_bound := (I.broad_initial σ θ c).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (frameCost_bounds I.comparison.one I.ordinary.one I.one).2.2.2
      I.size.1.le))

end FrameInputs
end PrefixLabels
end Curvature.Strategy.Provisional
