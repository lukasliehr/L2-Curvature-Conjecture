import Curvature.Analysis.GlobalInverse
import Curvature.Initial.NarrowCap.Estimate
import Curvature.Initial.SignedChart.Linear
import Curvature.Optical.Buffer.LabelDensity
import Curvature.Optical.Buffer.PhaseBound
import Curvature.Optical.RayVariation.Construction

/-!
# The affine part of the phase of a buffer

First step of Lemma `st:fd136-4:absorption`. A point `x` at time t has the labels of a point z of
the initial slice with `|x-z| ≤ t√Λ`. Hence `u(t,x,ω) - x·ω` is bounded in `C²(𝕊²)` for every `x`.
The label map `u ν + d_ωu` is a diffeomorphism of `ℝ³` whose Jacobian is at least `(A√Λ)⁻³`.
-/

open Filter Set Manifold
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere planeAt)
open Buffer Buffer.BufferSlab
open Dispersive (angularD)
open Initial (AngularChain.scalar CapArea.frame Coercivity.jet Coercivity.jet_zero Coercivity.size
  Coercivity.square)
open NormalData (Ψ)
open PhaseSlab (roundH)

/-! ### Angular jets -/

section Jets

variable {f g : Sphere → ℝ} {θ : Sphere}

/-- The round jets of a difference. -/
theorem jets_sub (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f θ) (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ g θ) :
    angularD (fun ν => f ν - g ν) θ = angularD f θ - angularD g θ ∧
      roundH (fun ν => f ν - g ν) θ = roundH f θ - roundH g θ := by
  have hd : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν => f ν - g ν) θ := hf.sub hg
  obtain ⟨h1,h2⟩ := PhaseSlab.angular_add hd hg
  have he : (fun ν => f ν - g ν + g ν) = f := funext fun ν => sub_add_cancel (f ν) (g ν)
  rw [he] at h1 h2
  exact ⟨eq_sub_of_add_eq h1.symm,eq_sub_of_add_eq h2.symm⟩

theorem linear_smooth (x : Space) (θ : Sphere) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν : Sphere => ⟪x,(ν:Space)⟫) θ :=
  (innerSL ℝ x).contDiff.contMDiff.contMDiffAt.comp θ (PhaseSlab.position_smooth θ)

/-- If f and g have the same first jet at θ, the jets of `f - x·ω` are bounded by those of
`g - z·ω`. -/
theorem transfer_jets (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f θ)
    (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ g θ) (x : Space) {z : Space} {I₀ E : ℝ} (h0 : f θ = g θ)
    (h1 : angularD f θ = angularD g θ) (h2 : ‖roundH f θ - roundH g θ‖ ≤ E)
    (hj : |g θ - ⟪z,(θ:Space)⟫| + ‖angularD (fun ν : Sphere => g ν - ⟪z,(ν:Space)⟫) θ‖ +
      ‖roundH (fun ν : Sphere => g ν - ⟪z,(ν:Space)⟫) θ‖ ≤ I₀) :
    |f θ - ⟪x,(θ:Space)⟫| ≤ I₀ + ‖z - x‖ ∧
      ‖angularD (fun ν : Sphere => f ν - ⟪x,(ν:Space)⟫) θ‖ ≤ I₀ + ‖z - x‖ ∧
      ‖roundH (fun ν : Sphere => f ν - ⟪x,(ν:Space)⟫) θ‖ ≤ I₀ + ‖z - x‖ + E := by
  obtain ⟨a1,a2⟩ := jets_sub hf (linear_smooth x θ)
  obtain ⟨b1,b2⟩ := jets_sub hg (linear_smooth z θ)
  obtain ⟨c1,c2⟩ := jets_sub (linear_smooth z θ) (linear_smooth x θ)
  have he : (fun ν : Sphere => ⟪z,(ν:Space)⟫ - ⟪x,(ν:Space)⟫) =
      fun ν : Sphere => ⟪z - x,(ν:Space)⟫ := funext fun ν => (inner_sub_left z x (ν:Space)).symm
  rw [he] at c1 c2
  obtain ⟨d0,d1,d2⟩ := PhaseSlab.linear_jets (z - x) θ
  rw [b1,b2] at hj
  rw [a1,a2,h0,h1]
  have n0 := abs_nonneg (g θ - ⟪z,(θ:Space)⟫)
  have n1 := norm_nonneg (angularD g θ - angularD (fun ν : Sphere => ⟪z,(ν:Space)⟫) θ)
  have n2 := norm_nonneg (roundH g θ - roundH (fun ν : Sphere => ⟪z,(ν:Space)⟫) θ)
  refine ⟨?_,?_,?_⟩
  · have e : g θ - ⟪x,(θ:Space)⟫ = (g θ - ⟪z,(θ:Space)⟫) + ⟪z - x,(θ:Space)⟫ := by
      rw [inner_sub_left]
      ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · have e : angularD g θ - angularD (fun ν : Sphere => ⟪x,(ν:Space)⟫) θ =
        (angularD g θ - angularD (fun ν : Sphere => ⟪z,(ν:Space)⟫) θ) +
          angularD (fun ν : Sphere => ⟪z - x,(ν:Space)⟫) θ := by
      rw [c1]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  · have e : roundH f θ - roundH (fun ν : Sphere => ⟪x,(ν:Space)⟫) θ =
        (roundH g θ - roundH (fun ν : Sphere => ⟪z,(ν:Space)⟫) θ) +
          roundH (fun ν : Sphere => ⟪z - x,(ν:Space)⟫) θ + (roundH f θ - roundH g θ) := by
      rw [c2]
      abel
    rw [e]
    exact (norm_add₃_le).trans (by linarith)

/-- The square sum of a jet of order at most two costs a factor two against its values on unit
vectors. -/
theorem size_of_values {K : ℝ} (hK : 0 ≤ K) {j : ℕ} (hj : j ≤ 2)
    (h : ∀ v : Fin j → planeAt θ, (∀ i, ‖v i‖ = 1) →
      |Initial.Coercivity.jet f j θ.val fun i => (v i).val| ≤ K) :
    Initial.Coercivity.size f j θ ≤ 2*K := by
  obtain ⟨b,hb⟩ : ∃ b, b = Initial.CapArea.frame θ := ⟨_,rfl⟩
  rw [Initial.Coercivity.size,Initial.Coercivity.square,← hb]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (Finset.sum_le_card_nsmul _ _ (K^2) fun a _ => ?_).trans ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h (fun i => b (a i)) fun i => b.norm_eq_one _) 2
  · rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    have h3 : (2:ℝ)^j ≤ 2^2 := pow_le_pow_right₀ one_le_two hj
    nlinarith [sq_nonneg K]

theorem size_zero_le (f : Sphere → ℝ) (θ : Sphere) : Initial.Coercivity.size f 0 θ ≤ 2*|f θ| :=
  size_of_values (abs_nonneg _) (by norm_num) fun v _ => by rw [Initial.Coercivity.jet_zero]

theorem size_first_le (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f θ) :
    Initial.Coercivity.size f 1 θ ≤ 2*‖angularD f θ‖ :=
  size_of_values (norm_nonneg _) (by norm_num) fun v hv => by
    have e : (fun i => (v i).val) = ![(v 0).val] := by
      funext i
      fin_cases i
      rfl
    rw [e,(Initial.AngularChain.scalar hf (v 0) (v 0)).1,← PhaseSlab.angularD_radial hf]
    exact ((angularD f θ).le_opNorm (v 0)).trans_eq (by rw [hv,mul_one])

theorem size_second_le (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f θ) :
    Initial.Coercivity.size f 2 θ ≤ 2*‖roundH f θ‖ :=
  size_of_values (norm_nonneg _) le_rfl fun v hv => by
    have e : (fun i => (v i).val) = ![(v 0).val,(v 1).val] := by
      funext i
      fin_cases i <;> rfl
    rw [e,(Initial.AngularChain.scalar hf (v 0) (v 1)).2,← PhaseSlab.roundH_apply]
    exact ((roundH f θ).le_opNorm₂ (v 0) (v 1)).trans_eq (by rw [hv,hv,mul_one,mul_one])

/-- The square sums of the round jets of order at most two cost a factor two against the operator
norms. -/
theorem size_le (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f θ) {K : ℝ} (h0 : |f θ| ≤ K)
    (h1 : ‖angularD f θ‖ ≤ K) (h2 : ‖roundH f θ‖ ≤ K) {j : ℕ} (hj : j ≤ 2) :
    Initial.Coercivity.size f j θ ≤ 2*K := by
  interval_cases j
  · linarith [size_zero_le f θ]
  · linarith [size_first_le hf]
  · linarith [size_second_le hf]

end Jets

/-! ### The phase of a buffer -/

variable {S Λ A ε I₀ t : ℝ} {B : BufferSlab S Λ}

/-- For every point the difference of the phase and of `x·ω` is bounded with its round derivatives
of order one and two. -/
theorem remainder_jets (h : B.Charts A) (ha : B.Aligned ε I₀) (ht : t ∈ Icc 0 S) (x : Space)
    (θ : Sphere) : |B.u (t,x,θ) - ⟪x,(θ:Space)⟫| ≤ I₀ + √Λ*t ∧
      ‖angularD (fun ν : Sphere => B.u (t,x,ν) - ⟪x,(ν:Space)⟫) θ‖ ≤ I₀ + √Λ*t ∧
      ‖roundH (fun ν : Sphere => B.u (t,x,ν) - ⟪x,(ν:Space)⟫) θ‖ ≤ I₀ + √Λ*t + A^2*t := by
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr B.pos.le
  obtain ⟨y,hy⟩ : ∃ y, y = Ψ B.u t θ x := ⟨_,rfl⟩
  have hX : B.X θ (t,y) = x := hy ▸ h.left θ ht x
  obtain ⟨z,hz⟩ : ∃ z, z = B.X θ (0,y) := ⟨_,rfl⟩
  have hΨ : Ψ B.u 0 θ z = Ψ B.u t θ x := hz ▸ (h.right θ h0 y).trans hy
  have hn : ‖z - x‖ ≤ √Λ * t := by
    have h1 := h.X_sub θ ht y
    rwa [hX,← hz,norm_sub_rev] at h1
  have hu : B.u (t,x,θ) = B.u (0,z,θ) := (congrArg WithLp.fst hΨ).symm
  have hd : angularD (fun ν => B.u (t,x,ν)) θ = angularD (fun ν => B.u (0,z,ν)) θ :=
    (congrArg WithLp.snd hΨ).symm
  have hH := h.hessian_ray ht θ y
  rw [hX,← hz] at hH
  obtain ⟨k0,k1,k2⟩ := transfer_jets (PhaseSlab.phase_smooth B.phase (p := (t,x)) ht (mem_univ θ))
    (PhaseSlab.phase_smooth B.phase (p := (0,z)) h0 (mem_univ θ)) x hu hd hH (ha.jets z θ)
  exact ⟨k0.trans (by linarith),k1.trans (by linarith),k2.trans (by linarith)⟩

/-- The phase at a fixed time is smooth in the position and the angle. -/
theorem slice_smooth (B : BufferSlab S Λ) (ht : t ∈ Icc 0 S) :
    Initial.NarrowCap.Smooth (NormalData.slice B.u t) :=
  NormalData.slice_smooth (I := Icc 0 S) (NormalData.param_iff_angles.mpr
    fun ξ hξ t ht x θ hθ _ => B.phase.smooth (chartAt Space x)
      (IsManifold.chart_mem_maximalAtlas x) ξ hξ t ht x (mem_chart_source _ x) θ ⟨hθ,mem_univ _⟩) ht

/-- The phase bound for the narrow cap estimate, with the affine part `x·ω`. -/
theorem affine_bound (h : B.Charts A) (ha : B.Aligned ε I₀) (ht : t ∈ Icc 0 S) (x : Space) :
    Initial.NarrowCap.AffineBound (NormalData.slice B.u t) x (2*(I₀ + A^2 + √Λ)) := by
  refine ⟨x,fun θ j hj => ?_⟩
  obtain ⟨h0,h1,h2⟩ := remainder_jets h ha ht x θ
  have ht1 := ht.2.trans B.S_le
  have k1 : √Λ*t ≤ √Λ := mul_le_of_le_one_right (Real.sqrt_nonneg _) ht1
  have k2 : A^2*t ≤ A^2 := mul_le_of_le_one_right (sq_nonneg _) ht1
  have k3 := sq_nonneg A
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun ν : Sphere => B.u (t,x,ν) - ⟪x,(ν:Space)⟫) θ :=
    (PhaseSlab.phase_smooth B.phase (p := (t,x)) ht (mem_univ θ)).sub (linear_smooth x θ)
  exact size_le (f := fun ν : Sphere => B.u (t,x,ν) - ⟪x,(ν:Space)⟫) hs
    (h0.trans (by linarith)) (h1.trans (by linarith)) (h2.trans (by linarith)) hj

/-- The label map in Cartesian coordinates is a diffeomorphism, with Jacobian at least
`(A√Λ)⁻³`. -/
theorem label_center (h : B.Charts A) (ht : t ∈ Icc 0 S) (ν : Sphere) :
    Initial.NarrowCap.Center (NormalData.slice B.u t) ν ((A*√Λ)⁻¹^3) := by
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  have hs : 0 < √Λ := Real.sqrt_pos.mpr B.Λ_pos
  have hc : 1 ≤ A*√Λ := h.scale_one_le
  obtain ⟨e,he⟩ := h.diffeo t ht ν
  let L : PhaseSpace ν ≃L[ℝ] Space := (Initial.SignedChart.iso ν).toContinuousLinearEquiv
  have hL (v : PhaseSpace ν) : ‖L v‖ = ‖v‖ := (Initial.SignedChart.iso ν).norm_map v
  have hΦ : Initial.Bounds.Φ (NormalData.slice B.u t) ν = fun x => L (Ψ B.u t ν x) :=
    funext fun x => Initial.SeedChart.chart_formula (slice_smooth B ht) ν x
  let d : Space ≃ₘ[ℝ] Space := e.trans L.toDiffeomorph
  have hd : ⇑d = Initial.Bounds.Φ (NormalData.slice B.u t) ν := by
    rw [hΦ]
    exact funext fun x => congrArg L (he x)
  refine ⟨⟨⟨d.toEquiv,d.contMDiff.of_le (by simp),d.symm.contMDiff.of_le (by simp)⟩,hd⟩,
    fun x => ?_⟩
  have hΨ : DifferentiableAt ℝ (Ψ B.u t ν) x := by
    have h1 : Ψ B.u t ν = ⇑e := funext fun y => (he y).symm
    rw [h1]
    exact (e.contMDiff.contDiff.differentiable (by simp)) x
  have hD (v : Space) : ‖fderiv ℝ (Initial.Bounds.Φ (NormalData.slice B.u t) ν) x v‖ =
      ‖fderiv ℝ (Ψ B.u t ν) x v‖ := by
    have h1 : HasFDerivAt (fun x => L (Ψ B.u t ν x)) ((L : PhaseSpace ν →L[ℝ] Space).comp
        (fderiv ℝ (Ψ B.u t ν) x)) x := L.toContinuousLinearMap.hasFDerivAt.comp x hΨ.hasFDerivAt
    rw [hΦ,h1.fderiv]
    exact hL _
  refine (euclidean_det_bounds (fderiv ℝ (Initial.Bounds.Φ (NormalData.slice B.u t) ν) x)
    (inv_pos.mpr (zero_lt_one.trans_le hc)) ((inv_le_one_of_one_le₀ hc).trans hc) fun v => ?_).1
  have hn := length_nonneg B.slab (t,x) v
  have hq := B.length_sq (p := (t,x)) ht v
  have hr : √Λ^2 = Λ := Real.sq_sqrt B.Λ_pos.le
  have h1 : ‖v‖ ≤ √Λ * B.slab.length (t,x) v := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h2 := B.lower t ht x v
    rw [inv_mul_le_iff₀ B.Λ_pos] at h2
    rw [mul_pow,hr,hq]
    exact h2
  have h2 : B.slab.length (t,x) v ≤ √Λ * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hr,hq]
    exact B.upper t ht x v
  rw [hD]
  constructor
  · rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hc)]
    calc ‖v‖ ≤ √Λ * B.slab.length (t,x) v := h1
      _ ≤ √Λ * (A * ‖fderiv ℝ (Ψ B.u t ν) x v‖) :=
        mul_le_mul_of_nonneg_left (h.inverse t ht ν x v) hs.le
      _ = _ := by ring
  · calc ‖fderiv ℝ (Ψ B.u t ν) x v‖ ≤ A * B.slab.length (t,x) v := h.forward t ht ν x v
      _ ≤ A * (√Λ * ‖v‖) := mul_le_mul_of_nonneg_left h2 hA.le
      _ = _ := by ring

end Curvature.Optical.CapProducts
