import Curvature.Aggregation.OrientedGram.PairRows
import Curvature.Aggregation.OrientedGram.PolarPair

/-!
# The signed row at a fixed physical point

Lemma `st:fd136-3:cross-synthesis`. For a separated order `o = (ν,ν')` in `Γ(Ω)` the spectral
section of `C(VF)U(G)` is Borel on the closed slab, converges absolutely at every point and is
integrable for `dV`. In the angle-independent orthonormal frame of the slice put `z = M_X(ω)`, `w =
M_X(ω')` and `D = z - w`. Then `VF = -D·P_ω(X)`, `U(G) = D·P_ω'(X)` and `q = -|D|²/2`. Polar
substitution in both frequencies turns the section into the integral of the two cap weights times
`-4 (D·W_X(ω)) conj (D·W_X(ω')) / |D|⁴` over the pairs of angles. The sum over the separated orders
replaces the weights by the mask of the caps, since `W_X` vanishes off `Ω`, and the one-sided
angular estimate after the change of variables `M_X` gives the bound.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Manifold RealInnerProductSpace Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere Vec σ embed pairMeasure separatedMask sourceIntegrand)
open CapInputs (pairDensity pairSection pairWeight)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open OrientedGram
open Slab (side)
open Spectral (Datum annulus)
open SpectralSum (SmoothAmp closedSlab mem_closedSlab spaceD spaceD_within)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p}

/-! ### Borel sections of the rows -/

/-- Every spectral section of a row of the second identity is Borel on the closed slab. -/
theorem OrientedGram.OrderedCaps.second_borel {S : ℝ} {hS : 0 < S}
    {D : NormalSlab (Time.Domain.closedInterval hS) Space Space} {P : SpherePhase D}
    {Λ c r K : ℝ} {ν ν' : Sphere} {η η' : Sphere → ℝ} {v : Space → ℂ}
    (h : OrderedCaps P Λ c r K ν ν' η η' v) {K₀ : Set Space} (hK : IsCompact K₀)
    {χ₀ : Event → ℝ} (hχ : ContDiffOn ℝ ∞ χ₀ (side (Icc 0 S) Space))
    (hs : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → χ₀ q = 0) (p : ℕ) (i) :
    Measurable ((side (Icc 0 S) Space).restrict (pairSection P η η' v fun q z =>
      secondRow P (cutFamily P χ₀ p) (cutFamily P χ₀ p) q z i)) := by
  have hF : P.JointFunction (cutFamily P χ₀ p) :=
    joint_complex (CapInputs.traceAmplitude_joint P p hχ)
  have hF₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ, cutFamily P χ₀ p q θ = 0 :=
    fun q hq hq' θ => by
      rw [cutFamily,CapInputs.traceAmplitude,hs q hq hq',zero_mul,zero_mul,Complex.ofReal_zero]
  have hq : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ (c / √Λ) ν ν',
      Canonical.q P q (unit z.1) (unit z.2) ≠ 0 :=
    fun q hq z hz => (neg_pos.mp (h.gap_pos.trans_le (h.gap hq hz))).ne
  exact (section_borel h.weights ((row_symbols hF hF hK.isClosed hF₀
    (fun _ hz => h.weights.nonzero hz) hq).2.2.2.2 i).borel).1

/-! ### The derivatives along the two screen vectors -/

section Slopes

variable {S η : ℝ} (X : SignedPrefix C S η) {x : Event} (hx : x.1 ∈ Icc 0 S)
include hx

/-- The derivative of the complex symbol along a spatial vector. -/
theorem SignedPrefix.symbol_space (r : ℕ) (θ : Sphere) (v : Space) :
    diff X.time (fun y => (X.f r y θ : ℂ)) x ((0:ℝ),v) =
      (spaceD (fun y => X.f r y θ) x v : ℂ) := by
  have h₁ : DifferentiableWithinAt ℝ (fun y => X.f r y θ) (closedSlab S) x :=
    ((X.f_smooth r).at_angle θ x (mem_closedSlab.mpr hx)).differentiableWithinAt (by simp)
  have h₂ := deriv_real (J := X.time) (φ := fun y => X.f r y θ) ⟨hx,mem_univ x.2⟩ h₁ ((0:ℝ),v)
  rw [h₂]
  exact congrArg Complex.ofReal (DFunLike.congr_fun (spaceD_within hx h₁).fderiv v).symm

/-- For `s = γ(N,N')` the derivative of `f_ω` along `N' - sN` is `P_ω·M_X(ω')`. -/
theorem SignedPrefix.slope_frame (r : ℕ) (θ θ' : Sphere) :
    spaceD (fun y => X.f r y θ) x
        (X.N x θ' - X.datum.slab.slice x (X.N x θ) (X.N x θ') • X.N x θ) =
      ⟪X.gradientVec r x θ,X.normalVec x θ'⟫ := by
  have h : ⟪X.gradientVec r x θ,X.normalVec x θ'⟫ = _ := SignedPrefix.frame_inner hx _ _
  rw [h,PhaseSlab.projN_apply,map_sub (spaceD (fun y => X.f r y θ) x),
    map_smul (spaceD (fun y => X.f r y θ) x),map_sub (X.datum.slab.slice x),
    map_smul (X.datum.slab.slice x)]
  change _ - _ = X.datum.slab.slice x (X.datum.slab.grad x fun y => X.f r y θ) (X.N x θ') -
    X.datum.slab.slice x (X.datum.slab.grad x fun y => X.f r y θ) (X.N x θ) *
      X.datum.slab.slice x (X.N x θ) (X.N x θ')
  rw [X.slope_pair hx,X.slope_pair hx,smul_eq_mul]
  exact congrArg (_ - ·) (mul_comm _ _)

end Slopes

namespace CrossData

variable (d : CrossData C)

/-- The cap system at the scale `Λ`. -/
abbrev system : CapSystem C.caps d.choice.j := d.X.system d.choice.j

/-- The separated orders `o = (ν,ν')` in `Γ(Ω)`. -/
def orders : Finset (Sphere × Sphere) := d.system.orderedPairs d.Ω

/-- The complex symbol of both slots. -/
def F (q : Event) (θ : Sphere) : ℂ := (d.X.f d.choice.r q θ : ℂ)

/-- The spectral section `𝒞_o[C(VF)U(G)]`. -/
def crossSection (o : Sphere × Sphere) : Event → ℂ :=
  pairSection d.X.phase (d.system.η o.1) (d.system.η o.2) d.choice.h
    fun q z => secondRow d.X.phase d.F d.F q z 0

variable {d} {x : Event}

/-! ### The symbol at one point -/

/-- `C(VF)U(G) = -4 (D·P_ω)(D·P_ω') / (λλ'|D|⁴)` at every point of the closed slab. -/
theorem cross_symbol (hx : x.1 ∈ Icc 0 d.S) (z : Space × Space) :
    secondRow d.X.phase d.F d.F x z 0 =
      ((-4 * (⟪d.M x (unit z.1) - d.M x (unit z.2),d.P x (unit z.1)⟫ *
        ⟪d.M x (unit z.1) - d.M x (unit z.2),d.P x (unit z.2)⟫) /
          ‖d.M x (unit z.1) - d.M x (unit z.2)‖ ^ 4 : ℝ) : ℂ) *
        (((‖z.1‖ : ℝ) : ℂ)⁻¹ * ((‖z.2‖ : ℝ) : ℂ)⁻¹) := by
  have ha (θ θ' : Sphere) : ⟪d.M x θ,d.M x θ'⟫ =
      d.X.datum.slab.slice x (d.X.N x θ) (d.X.N x θ') := SignedPrefix.frame_inner hx _ _
  have hs (θ θ' : Sphere) : d.X.datum.slab.slice x (d.X.N x θ) (d.X.N x θ') =
      d.X.datum.slab.slice x (d.X.N x θ') (d.X.N x θ) := by
    rw [← ha,← ha,real_inner_comm]
  have h₀ (θ : Sphere) : ⟪d.M x θ,d.P x θ⟫ = 0 := SignedPrefix.normal_gradient hx _ θ
  have h₁ (θ θ' : Sphere) : diff d.X.time (fun y => d.F y θ) x
      ((0:ℝ),d.X.N x θ' - d.X.datum.slab.slice x (d.X.N x θ) (d.X.N x θ') • d.X.N x θ) =
        ((-⟪d.M x θ - d.M x θ',d.P x θ⟫ : ℝ) : ℂ) := by
    refine (d.X.symbol_space hx _ θ _).trans (congrArg Complex.ofReal ?_)
    rw [d.X.slope_frame hx,inner_sub_left,h₀,zero_sub,neg_neg,real_inner_comm]
    rfl
  have h₂ : diff d.X.time (fun y => d.F y (unit z.2)) x
      ((0:ℝ),Canonical.U d.X.phase x (unit z.1) (unit z.2)) =
        ((⟪d.M x (unit z.1) - d.M x (unit z.2),d.P x (unit z.2)⟫ : ℝ) : ℂ) := by
    have h := h₁ (unit z.2) (unit z.1)
    rw [← hs (unit z.1) (unit z.2),← inner_neg_left,neg_sub] at h
    exact h
  have h₃ : Canonical.q d.X.phase x (unit z.1) (unit z.2) =
      -‖d.M x (unit z.1) - d.M x (unit z.2)‖ ^ 2 / 2 := by
    change d.X.datum.slab.slice x (d.X.N x (unit z.1)) (d.X.N x (unit z.2)) - 1 = _
    have n (θ : Sphere) : ‖d.M x θ‖ = 1 := SignedPrefix.norm_normalVec hx θ
    rw [← ha,norm_sub_sq_real,n,n]
    ring
  change (Canonical.cPair d.X.phase x (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ : ℂ) *
    (diff d.X.time (fun y => d.F y (unit z.1)) x
      ((0:ℝ),Canonical.V d.X.phase x (unit z.1) (unit z.2)) *
        diff d.X.time (fun y => d.F y (unit z.2)) x
          ((0:ℝ),Canonical.U d.X.phase x (unit z.1) (unit z.2))) = _
  rw [h₂,show diff d.X.time (fun y => d.F y (unit z.1)) x
    ((0:ℝ),Canonical.V d.X.phase x (unit z.1) (unit z.2)) = _ from h₁ (unit z.1) (unit z.2),
    Canonical.cPair,h₃,← Complex.ofReal_inv,← Complex.ofReal_inv,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  generalize ‖d.M x (unit z.1) - d.M x (unit z.2)‖ = m
  ring

/-! ### The section as an angular integral -/

variable (d) in
/-- The angular factor `-4 η_ν(ω) η_ν'(ω') (D·P_ω)(D·P_ω') / |D|⁴` of the order `o`. -/
def angularFactor (x : Event) (o : Sphere × Sphere) (p : Sphere × Sphere) : ℝ :=
  d.system.η o.1 p.1 * d.system.η o.2 p.2 *
    (-4 * (⟪d.M x p.1 - d.M x p.2,d.P x p.1⟫ * ⟪d.M x p.1 - d.M x p.2,d.P x p.2⟫) /
      ‖d.M x p.1 - d.M x p.2‖ ^ 4)

private theorem exp_split (a b : ℝ) : Complex.exp (Complex.I * ↑(a - b)) =
    Complex.exp (Complex.I * ↑a) * conj (Complex.exp (Complex.I * ↑b)) := by
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

/-- The density of the section at `ξ = λω`, `ξ' = λ'ω'`. -/
theorem density_ray (hx : x.1 ∈ Icc 0 d.S) (o : Sphere × Sphere) (r r' : Ioi (0:ℝ))
    (θ θ' : Sphere) : pairDensity d.X.phase (d.system.η o.1) (d.system.η o.2) d.choice.h
        (fun q z => secondRow d.X.phase d.F d.F q z 0) x
          (r.val • (θ : Space),r'.val • (θ' : Space)) =
      (d.angularFactor x o (θ,θ') : ℂ) *
        ((Complex.exp (Complex.I * ↑(r.val*d.u x θ)) * (((r.val : ℝ) : ℂ)⁻¹ *
            d.choice.h (r.val • (θ : Space)))) *
          conj (Complex.exp (Complex.I * ↑(r'.val*d.u x θ')) * (((r'.val : ℝ) : ℂ)⁻¹ *
            d.choice.h (r'.val • (θ' : Space))))) := by
  have e₁ : unit (r.val • (θ : Space)) = θ := Initial.RowRadial.unit_ray θ r.2
  have e₂ : unit (r'.val • (θ' : Space)) = θ' := Initial.RowRadial.unit_ray θ' r'.2
  have n₁ : ‖r.val • (θ : Space)‖ = r.val := by
    rw [norm_smul,Real.norm_of_nonneg r.2.le,norm_eq_of_mem_sphere,mul_one]
  have n₂ : ‖r'.val • (θ' : Space)‖ = r'.val := by
    rw [norm_smul,Real.norm_of_nonneg r'.2.le,norm_eq_of_mem_sphere,mul_one]
  have h₁ : Canonical.Φ d.X.phase x θ θ' r.val r'.val = r.val * d.u x θ - r'.val * d.u x θ' := rfl
  rw [pairDensity,pairWeight,cross_symbol hx]
  simp only [e₁,e₂,n₁,n₂]
  rw [h₁,exp_split,angularFactor,map_mul,map_mul,map_inv₀,Complex.conj_ofReal]
  push_cast
  ring

/-- At an absolutely convergent point the section is the integral of the angular factor times the
two radial representatives. -/
theorem section_angular (hx : x.1 ∈ Icc 0 d.S) (o : Sphere × Sphere)
    (hi : Integrable (pairDensity d.X.phase (d.system.η o.1) (d.system.η o.2) d.choice.h
      (fun q z => secondRow d.X.phase d.F d.F q z 0) x)) :
    Integrable (fun p : Sphere × Sphere => (d.angularFactor x o p : ℂ) *
      (d.H (d.u x p.1) p.1 * conj (d.H (d.u x p.2) p.2))) pairMeasure ∧
    d.crossSection o x = ∫ p : Sphere × Sphere, (d.angularFactor x o p : ℂ) *
      (d.H (d.u x p.1) p.1 * conj (d.H (d.u x p.2) p.2)) ∂pairMeasure :=
  section_polar d.Λ_pos d.datum (u := d.u x) (A := fun p => (d.angularFactor x o p : ℂ)) hi
    (density_ray hx o)

/-! ### The sum over the separated orders -/

variable (d) in
theorem scale_mul : d.Λ ^ ((1:ℝ)/2) * d.ρ = 1 := by
  rw [ρ,← Real.rpow_add d.Λ_pos,show (1:ℝ)/2 + -(1:ℝ)/2 = 0 by norm_num,Real.rpow_zero]

variable (d) in
/-- The weights of the caps, for the mask with `ρ = Λ^(-1/2)`. -/
theorem cap_partition : Angular.CapWeights d.system.Γ d.ρ C.caps.c d.system.η where
  measurable := d.system.borel
  nonneg i hi z := (d.system.mem i hi z).1
  total := d.system.sum
  support i hi _ hz := mem_closedBall.mp (d.system.support i hi (subset_tsupport _ hz))

/-- For two angles of `Ω` the sum of the weights over the separated orders in `Γ(Ω)` is the full
mask. -/
theorem orders_mask {θ θ' : Sphere} (hθ : θ ∈ d.Ω) (hθ' : θ' ∈ d.Ω) :
    ∑ o ∈ d.orders, d.system.η o.1 θ * d.system.η o.2 θ' =
      separatedMask d.system.Γ d.ρ C.caps.r d.system.η (θ,θ') := by
  classical
  have hr : 0 < C.caps.r := zero_lt_one.trans_le C.caps.one_le_r
  have hq : 0 < d.Λ ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos d.Λ_pos _
  have hs (ν ν' : Sphere) : C.caps.r ≤ d.system.r ν ν' ↔ C.caps.r * d.ρ ≤ dist ν ν' := by
    have h₁ : d.system.r ν ν' = d.Λ ^ ((1:ℝ)/2) * dist ν ν' :=
      congrArg (d.Λ ^ ((1:ℝ)/2) * ·) (d.system.ϑ_dist ν ν')
    rw [h₁,← mul_le_mul_iff_right₀ hq (b := C.caps.r * d.ρ),
      show d.Λ ^ ((1:ℝ)/2) * (C.caps.r * d.ρ) = C.caps.r * (d.Λ ^ ((1:ℝ)/2) * d.ρ) by ring,
      d.scale_mul,mul_one]
  rw [separatedMask,← Finset.sum_product',← Finset.sum_filter]
  refine Finset.sum_subset (fun o ho => ?_) fun o ho ho' => ?_
  · obtain ⟨h₁,h₂,h₃⟩ := CapSystem.mem_orderedPairs.mp ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(d.system.mem_centres.mp h₁).1,
      (d.system.mem_centres.mp h₂).1⟩,(hs _ _).mp h₃.2⟩
  · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ho
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp h₁
    by_contra h₅
    have h₆ : θ ∈ d.system.B o.1 := by_contra fun h =>
      h₅ (by rw [d.system.η_off h₃ h,zero_mul])
    have h₇ : θ' ∈ d.system.B o.2 := by_contra fun h =>
      h₅ (by rw [d.system.η_off h₄ h,mul_zero])
    refine ho' (CapSystem.mem_orderedPairs.mpr ⟨d.system.mem_centres.mpr ⟨h₃,θ,h₆,hθ⟩,
      d.system.mem_centres.mpr ⟨h₄,θ',h₇,hθ'⟩,fun he => ?_,(hs _ _).mpr h₂⟩)
    rw [he,dist_self] at h₂
    exact h₂.not_gt (mul_pos hr d.ρ_pos)

/-- `D·W_X(ω) = H(u_ω(X),ω) (D·P_ω(X))`. -/
theorem dot_W (D : Space) (θ : Sphere) :
    Angular.dot (embed ℂ D) (d.W x θ) = d.H (d.u x θ) θ * (⟪D,d.P x θ⟫ : ℂ) := by
  rw [Angular.dot,PiLp.inner_apply,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [W,RCLike.inner_apply]
  ring

/-- The integrand of the sum is that of the mask theorem. -/
theorem sum_integrand (hx : x.1 ∈ Icc 0 d.S) {M : Sphere ≃ᵐ Sphere} (hM : ⇑M = d.X.normalMap hx)
    (p : Sphere × Sphere) : ∑ o ∈ d.orders, (d.angularFactor x o p : ℂ) *
        (d.H (d.u x p.1) p.1 * conj (d.H (d.u x p.2) p.2)) =
      sourceIntegrand M (separatedMask d.system.Γ d.ρ C.caps.r d.system.η) (d.W x) p := by
  have hv (θ : Sphere) : (M θ : Space) = d.M x θ := by rw [hM]; rfl
  rw [sourceIntegrand]
  simp only [hv,dot_W,map_mul,Complex.conj_ofReal]
  by_cases h₁ : p.1 ∈ d.Ω
  · by_cases h₂ : p.2 ∈ d.Ω
    · rw [← Finset.sum_mul,← Complex.ofReal_sum]
      have h₃ : ∑ o ∈ d.orders, d.angularFactor x o p =
          separatedMask d.system.Γ d.ρ C.caps.r d.system.η p *
            (-4 * (⟪d.M x p.1 - d.M x p.2,d.P x p.1⟫ * ⟪d.M x p.1 - d.M x p.2,d.P x p.2⟫) /
              ‖d.M x p.1 - d.M x p.2‖ ^ 4) := by
        rw [← orders_mask h₁ h₂,Finset.sum_mul]
        rfl
      rw [h₃]
      push_cast
      ring
    · simp only [d.H_off h₂,map_zero,mul_zero,zero_mul,Finset.sum_const_zero]
  · simp only [d.H_off h₁,mul_zero,zero_mul,Finset.sum_const_zero]

/-! ### Absolute convergence and the bound at a point -/

theorem mem_ball {ν α : Sphere} : α ∈ d.system.B ν ↔ ‖α.val - ν.val‖ ≤ C.caps.c / √d.Λ := by
  rw [CapSystem.mem_B,(C.caps.δ_eq d.choice.j).1]
  rfl

theorem gap_eq {q : Event} (hq : q.1 ∈ Icc 0 d.S) (α β : Sphere) :
    Canonical.gap d.X.phase q α β = ‖d.M q α - d.M q β‖ := by
  refine (d.X.frame.vector_norm hq _).symm.trans (congrArg norm (PiLp.ext fun i => ?_))
  change d.X.datum.slab.slice q (d.X.N q α - d.X.N q β) _ = _
  rw [map_sub,sub_apply]
  rfl

/-- The caps of a separated order satisfy the hypotheses of `st:p1-adjoint:identity` with the global
chord constant. -/
theorem ordered_caps {K : ℝ} (hK : d.X.ChordConstant K) {o : Sphere × Sphere} (ho : o ∈ d.orders) :
    OrderedCaps d.X.phase d.Λ C.caps.c C.caps.r K o.1 o.2 (d.system.η o.1) (d.system.η o.2)
      d.choice.h := by
  obtain ⟨h₁,h₂,h₃⟩ := CapSystem.mem_orderedPairs.mp ho
  have m₁ := (d.system.mem_centres.mp h₁).1
  have m₂ := (d.system.mem_centres.mp h₂).1
  exact
    { one_le := d.one_le_Λ
      pos := C.caps.c_mem.1
      aperture := by linarith [C.caps.c_mem.2,C.caps.one_le_r]
      one_le_K := hK.1
      separated := by
        rw [Real.sqrt_eq_rpow]
        exact h₃.2
      chord := fun q hq α _ β _ => by
        rw [gap_eq hq.1]
        by_cases h : α = β
        · rw [h,sub_self,norm_zero,mul_zero]
          exact norm_nonneg _
        · have h₅ : 0 < ‖(α : Space) - β‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun he => h (Subtype.ext he))
          exact (le_div_iff₀ h₅).mp (hK.2 q hq.1 α β h).1
      weights :=
        { scale := d.Λ_pos
          datum := d.datum
          borel := d.system.borel _ m₁
          borel' := d.system.borel _ m₂
          range := d.system.mem _ m₁
          range' := d.system.mem _ m₂
          off := fun _ h => d.system.η_off m₁ fun h' => h.not_ge (d.mem_ball.mp h')
          off' := fun _ h => d.system.η_off m₂ fun h' => h.not_ge (d.mem_ball.mp h') } }

/-- For a separated order the row converges absolutely at every point, is Borel on the closed slab
and is integrable for `dV`. -/
theorem section_row {K : ℝ} (hK : d.X.ChordConstant K) {o : Sphere × Sphere} (ho : o ∈ d.orders) :
    AbsoluteRow d.X.phase (d.system.η o.1) (d.system.η o.2) d.choice.h
        (fun q z => secondRow d.X.phase d.F d.F q z 0) ∧
      Measurable ((side (Icc 0 d.S) Space).restrict (d.crossSection o)) := by
  have hχ : ContDiffOn ℝ ∞ (fun q : Event => C.χ₀ q.2) (side (Icc 0 d.S) Space) :=
    (C.smooth.comp contDiff_snd).contDiffOn
  have hs : ∀ q ∈ side (Icc 0 d.S) Space, q.2 ∉ tsupport C.χ₀ → C.χ₀ q.2 = 0 :=
    fun _ _ h => image_eq_zero_of_notMem_tsupport h
  exact ⟨((d.ordered_caps hK ho).adjoints (χ₀ := fun q => C.χ₀ q.2) C.compact hχ hs
    d.choice.r).second_absolute.2 0,
    (d.ordered_caps hK ho).second_borel (χ₀ := fun q => C.χ₀ q.2) C.compact hχ hs d.choice.r 0⟩

theorem W_angle (hx : x.1 ∈ Icc 0 d.S) : Measurable (d.W x) := by
  have h : Measurable fun θ : Sphere =>
      ((⟨x,mem_closedSlab.mpr hx⟩ : ↥(closedSlab d.S)),θ) := measurable_prodMk_left
  have h' := d.W_borel.comp h
  exact h'

/-- `R_rad(X)` is the square of the norm of `W_X` in `L²(σ)`. -/
theorem square_norm (hx : x.1 ∈ Icc 0 d.S) :
    MemLp (d.W x) 2 σ ∧ lpNorm (d.W x) 2 σ ^ 2 = (d.radialSquare x).toReal := by
  have h₁ := (W_angle hx).aestronglyMeasurable (μ := σ)
  have h₂ : eLpNorm (d.W x) 2 σ ^ 2 = d.radialSquare x := by
    rw [radialSquare]
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := d.W x) (μ := σ) (p := 2) two_ne_zero
  have h₃ := d.square_finite hx
  rw [← h₂] at h₃
  refine ⟨⟨h₁,(ENNReal.pow_lt_top_iff.mp h₃).resolve_right two_ne_zero⟩,?_⟩
  rw [← toReal_eLpNorm h₁,← ENNReal.toReal_pow,h₂]

/-- The normal map at one point as a Borel isomorphism with its Jacobian, for every admissible chord
constant. -/
theorem normal_transport {K : ℝ} (hK : d.X.ChordConstant K) (hx : x.1 ∈ Icc 0 d.S) :
    ∃ (M : Sphere ≃ᵐ Sphere) (J : Sphere → ℝ), ⇑M = d.X.normalMap hx ∧
      (∀ z w, z ≠ w → dist (M z) (M w) / dist z w ∈ Icc K⁻¹ K) ∧ Measurable J ∧
      (∀ z, (K ^ 2)⁻¹ ≤ J z ∧ J z ≤ K ^ 2) ∧
      MeasurePreserving M (σ.withDensity fun z => ENNReal.ofReal (J z)) σ := by
  obtain ⟨-,-,h₁,h₂,M,hM,h₃⟩ := Angular.cross_map (d.X.normalMap_smooth hx) (by norm_num) le_rfl
    (d.differential.map_bounds hx)
  have hd (z w : Sphere) (hw : z ≠ w) :
      dist (d.X.normalMap hx z) (d.X.normalMap hx w) / dist z w ∈ Icc K⁻¹ K := by
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    exact hK.2 x hx z w hw
  exact ⟨M,_,hM,fun z w hw => by rw [hM]; exact hd z w hw,h₁.measurable,
    h₂ K hK.1 ((Angular.chord_bounds_iff _ K).mpr hd),h₃⟩

/-- The one-sided estimate for the sum of the angular integrands. -/
theorem mask_bound {K : ℝ} (hK : d.X.ChordConstant K) (hx : x.1 ∈ Icc 0 d.S) :
    ∃ M : Sphere ≃ᵐ Sphere, ⇑M = d.X.normalMap hx ∧
      (∫ p, sourceIntegrand M (separatedMask d.system.Γ d.ρ C.caps.r d.system.η) (d.W x) p
        ∂pairMeasure).re ≤
      Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) * K ^ 2 *
        (d.radialSquare x).toReal := by
  obtain ⟨M,J,hM,h₁,h₂,h₃,h₄⟩ := normal_transport hK hx
  obtain ⟨h₅,h₆⟩ := square_norm hx
  have hr : 2 * C.caps.c < C.caps.r := by linarith [C.caps.c_mem.2,C.caps.one_le_r]
  have ht (z : Sphere) : Angular.dot (embed ℂ (M z)) (d.W x z) = 0 := by
    rw [hM]
    exact d.W_tangent hx z
  rw [← h₆]
  exact ⟨M,hM,(Angular.cross_mask hK.1 h₁ h₂ h₃ h₄ d.ρ_pos (mul_pos two_pos C.caps.c_mem.1) hr
    d.cap_partition (W_angle hx) h₅ ht).2.2.2⟩

/-- The signed bound at one point of the closed slab. -/
theorem section_bound {K : ℝ} (hK : d.X.ChordConstant K) (hx : x.1 ∈ Icc 0 d.S) :
    ∑ o ∈ d.orders, (d.crossSection o x).re ≤
      Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) * K ^ 2 *
        (d.radialSquare x).toReal := by
  obtain ⟨M,hM,h₁⟩ := mask_bound hK hx
  have h₂ (o) (ho : o ∈ d.orders) :=
    d.section_angular hx o ((d.section_row hK ho).1.point x ⟨hx,mem_univ _⟩)
  have h₃ : ∑ o ∈ d.orders, d.crossSection o x =
      ∫ p, sourceIntegrand M (separatedMask d.system.Γ d.ρ C.caps.r d.system.η) (d.W x) p
        ∂pairMeasure := by
    rw [Finset.sum_congr rfl fun o ho => (h₂ o ho).2,
      ← integral_finsetSum _ fun o ho => (h₂ o ho).1]
    exact integral_congr_ae (.of_forall fun p => sum_integrand hx hM p)
  rw [← Complex.re_sum,h₃]
  exact h₁

variable (d) in
/-- **Lemma** `st:fd136-3:cross-synthesis`. For an admissible chord constant `K_N` the spectral
sections `𝒞_o[C(VF)U(G)]` of the separated orders in `Γ(Ω)` converge absolutely at every point of
the closed slab, are Borel there and are integrable for `dV`. At every `X` the sum of their real
parts is at most `K(c_m,C₁) K_N² R_rad(X)`, where `K(c,C) = 8π(1+C/c)`,
`c_m = (r_*-2c_*)/K_N` and `C₁ = K_N(r_*+2c_*)`. -/
theorem cross_synthesis {K : ℝ} (hK : d.X.ChordConstant K) :
    (∀ o ∈ d.orders,
      (∀ x : Event, x.1 ∈ Icc 0 d.S → Integrable (pairDensity d.X.phase (d.system.η o.1)
        (d.system.η o.2) d.choice.h (fun q z => secondRow d.X.phase d.F d.F q z 0) x)) ∧
      Measurable ((side (Icc 0 d.S) Space).restrict (d.crossSection o)) ∧
      Integrable (d.crossSection o) d.X.dV) ∧
    ∀ x : Event, x.1 ∈ Icc 0 d.S → ∑ o ∈ d.orders, (d.crossSection o x).re ≤
      Angular.angularConstant (C.caps.chordLower K) (C.caps.chordUpper K) * K ^ 2 *
        (d.radialSquare x).toReal :=
  ⟨fun _ ho => ⟨fun _ hx => (d.section_row hK ho).1.point _ ⟨hx,mem_univ _⟩,
    (d.section_row hK ho).2,(d.section_row hK ho).1.bulk_section⟩,fun _ hx => section_bound hK hx⟩

end CrossData

end Curvature.Aggregation
