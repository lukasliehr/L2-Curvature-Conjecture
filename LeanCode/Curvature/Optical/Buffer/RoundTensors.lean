import Curvature.Exterior.Phase.Physical
import Curvature.Optical.PhaseSlab.AngularProducts
import Curvature.Weighted.Ordered

/-!
# Round tensors and ordered Cartesian derivatives

For `st:fd115-1:exterior-input`. The first two round covariant derivatives of the exterior estimates
are the differential and the Hessian on the sphere, and their lengths are the square sums over an
orthonormal basis of the tangent plane. An ordered Cartesian derivative is the derivative of its
multi-index, so the array of all ordered derivatives of order `r` costs a factor `√3^r`.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open Chart (Form)
open Dispersive (angularD)
open Exterior.RoundJets (joint)
open Initial.CapArea (Frame)
open Initial.Coercivity (radial radial_unit)
open PhaseSlab (roundH length₁ length₂ planeBasis)
open Sobolev (axis MultiIndex coordinateDirections directional)
open Weighted (degree)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Sphere → V} {θ : Sphere}

/-! ### The first two round derivatives -/

/-- The first round derivative of the exterior estimates is the differential on the sphere. -/
theorem roundJet_one (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,V) ∞ f θ) (v : planeAt θ)
    {w : Fin 1 → Space} (hw : w 0 = v.val) :
    Exterior.RoundJets.angular f 1 θ.val w = angularD f θ v := by
  rw [Exterior.RoundJets.angular_first,PhaseSlab.angularD_radial hf,hw]
  rfl

/-- The second round derivative of the exterior estimates is the round Hessian. -/
theorem roundJet_two (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,V) ∞ f θ) (v e : planeAt θ)
    {w : Fin 2 → Space} (h0 : w 0 = v.val) (h1 : w 1 = e.val) :
    Exterior.RoundJets.angular f 2 θ.val w = roundH f θ v e := by
  let c : V ≃L[ℝ] (Space [×0]→L[ℝ] V) :=
    (continuousMultilinearCurryFin0 ℝ Space V).symm.toContinuousLinearEquiv
  let L : (Space →L[ℝ] V) →L[ℝ] (Space [×1]→L[ℝ] V) :=
    (Exterior.RoundJets.uncurry V 0).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ Space V (Space [×0]→L[ℝ] V) c.toContinuousLinearMap)
  have hL (A : Space →L[ℝ] V) (z : Fin 1 → Space) : L A z = A (z 0) := rfl
  have hg : Exterior.RoundJets.angular f 1 = L ∘ fderiv ℝ (f ∘ radial) := by
    funext x
    refine ContinuousMultilinearMap.ext fun z => ?_
    rw [Exterior.RoundJets.angular_first,Function.comp_apply,hL]
  have h2 : (1:WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [one_add_one_eq_two]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hd : DifferentiableAt ℝ (fderiv ℝ (f ∘ radial)) θ.val :=
    ((Initial.AngularChain.extension hf).fderiv_right h2).differentiableAt one_ne_zero
  rw [Exterior.RoundJets.angular_step,hg,(L.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv,
    Fin.sum_univ_one,Function.comp_apply,hL]
  change fderiv ℝ (fderiv ℝ (f ∘ radial)) θ.val (w 0) (w 1) -
    fderiv ℝ (f ∘ radial) θ.val (Function.update (Fin.tail w) 0 (⟪w 0,w 1⟫ • θ.val) 0) = _
  rw [Function.update_self,h0,h1]
  rfl

variable {g : Form V} (hg : ∀ x, g x x = ‖x‖^2)
include hg

/-- The length of the first round derivative. -/
theorem roundJet_length_one (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,V) ∞ f θ) (b : Frame θ) :
    Exterior.RoundJets.length b (Exterior.RoundJets.angular f 1 θ.val) =
      length₁ g (angularD f θ) := by
  rw [PhaseSlab.length₁_basis g _ b,Exterior.RoundJets.length]
  refine congrArg Real.sqrt ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hg,roundJet_one hf (b a) rfl]

/-- The length of the second round derivative. -/
theorem roundJet_length_two (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,V) ∞ f θ) (b : Frame θ) :
    Exterior.RoundJets.length b (Exterior.RoundJets.angular f 2 θ.val) =
      length₂ g (roundH f θ) := by
  rw [PhaseSlab.length₂_basis g _ b,Exterior.RoundJets.length]
  refine congrArg Real.sqrt ?_
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hg,roundJet_two hf (b a) (b c) rfl rfl]

omit hg

/-! ### Ordered Cartesian derivatives -/

/-- The length of the array of all ordered Cartesian derivatives of order `r`, as a Euclidean square
sum. -/
def cartesianPartials (r : ℕ) (f : Space → V) (x : Space) : ℝ :=
  √(∑ I : Fin r → Fin 3, ‖iteratedFDeriv ℝ r f x fun a => axis (I a)‖ ^ 2)

/-- The length `|∂_x^r ∇_ω^l F|` of the array of all ordered Cartesian derivatives of the covariant
round derivative of order `l`, with the square sum over a frame `b` in the angular slots. -/
def roundPartials (r l : ℕ) (F : Space × Sphere → V) (x : Space) (b : Frame θ) : ℝ :=
  √(∑ I : Fin r → Fin 3, Exterior.RoundJets.length b
    (iteratedFDeriv ℝ r (fun y => joint F l (y,θ.val)) x fun a => axis (I a)) ^ 2)

variable {O : Set Space} {h : Space → V} {x : Space} {r : ℕ}

/-- An ordered derivative is the derivative of its multi-index. -/
theorem ordered_partial (ho : IsOpen O) (hh : ContDiffOn ℝ ∞ h O) (hx : x ∈ O)
    (I : Fin r → Fin 3) : iteratedFDeriv ℝ r h x (fun a => axis (I a)) =
      directional (coordinateDirections (Weighted.multiplicity I)) h x := by
  have hr : ContDiffOn ℝ r h O := hh.of_le (by exact_mod_cast le_top)
  have h1 := (Sobolev.commuting_partials ho hr le_rfl (fun a => axis (I a)) (.refl _) hx).1
  have h2 : Weighted.directions I = List.ofFn fun a => axis (I a) := by
    rw [Weighted.directions,List.map_ofFn]
    rfl
  rw [← h1,← h2]
  exact Sobolev.directional_perm ho hr (by simp [Weighted.directions])
    (Weighted.directions_perm I) hx

/-- Counting squares: `3^r` ordered derivatives with a common bound. -/
theorem ordered_count {n : (Fin r → Fin 3) → ℝ} {C : ℝ} (hC : 0 ≤ C) (h0 : ∀ I, 0 ≤ n I)
    (h1 : ∀ I, n I ≤ C) : √(∑ I, n I ^ 2) ≤ √3 ^ r * C := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum fun I _ => pow_le_pow_left₀ (h0 I) (h1 I) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,mul_pow,← pow_mul,mul_comm r 2,pow_mul,Real.sq_sqrt (by norm_num)]
  push_cast
  rfl

/-- Bounds for all multi-indices of degree `r` bound the array of ordered derivatives. -/
theorem cartesianPartials_le (ho : IsOpen O) (hh : ContDiffOn ℝ ∞ h O) (hx : x ∈ O) {C : ℝ}
    (hC : 0 ≤ C) (h1 : ∀ γ : MultiIndex 3, degree γ = r →
      ‖directional (coordinateDirections γ) h x‖ ≤ C) : cartesianPartials r h x ≤ √3 ^ r * C :=
  ordered_count hC (fun _ => norm_nonneg _) fun I => by
    rw [ordered_partial ho hh hx]
    exact h1 _ (Weighted.degree_multiplicity I)

theorem roundPartials_le {l : ℕ} {F : Space × Sphere → V} (b : Frame θ) (ho : IsOpen O)
    (hh : ContDiffOn ℝ ∞ (fun y => joint F l (y,θ.val)) O) (hx : x ∈ O) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ γ : MultiIndex 3, degree γ = r →
      Exterior.RoundJets.length b (Exterior.RoundJets.mixed F γ l x θ) ≤ C) :
    roundPartials r l F x b ≤ √3 ^ r * C :=
  ordered_count hC (fun _ => Real.sqrt_nonneg _) fun I => by
    rw [ordered_partial ho hh hx]
    exact h1 _ (Weighted.degree_multiplicity I)

end Curvature.Optical.Buffer
