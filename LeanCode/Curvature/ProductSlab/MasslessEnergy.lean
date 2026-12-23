import Curvature.ProductSlab.ComplexForcing
import Curvature.ProductSlab.Restriction

/-!
# Fixed-face energy from any cap

Theorem `st:bobo6:massless:energy`. The multiplier premise on the full product restricts to the
window. The real estimates of the preceding lemmas hold with the constant `50 C₁`, including the
comparison of the time-integrated and the volume forcing norms. Adding the estimates of the real
and imaginary parts gives the complex ones with `C = 100 C₁`, uniformly in the cap, the faces
and the window.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq Test differentialSupport)
open Optical.NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {𝕜 : Type*} [RCLike 𝕜]

/-- The finiteness of all norms of a test in the energy estimates. -/
structure FiniteNorms (D : Data S) (W : Window S) (φ : W.J × Space → 𝕜) : Prop where
  first : D.firstNorm W φ < ⊤
  comm : D.commTotal W φ < ⊤
  acc : D.accTotal W φ < ⊤
  sourceMixed : D.sourceMixed W φ < ⊤
  sourceTotal : D.sourceTotal W φ < ⊤
  JF : D.JF W φ < ⊤
  BF : D.BF W φ < ⊤
  Y : D.Y W φ < ⊤
  Z : D.Z W φ < ⊤
  D₂ : ∀ s, D.D₂ W φ s < ⊤
  Z₀ : ∀ s, D.Z₀ W φ s < ⊤
  normal : ∀ s, D.normalNorm W φ s < ⊤
  hess : ∀ t, D.hessNorm W φ t < ⊤
  second : ∀ t, D.secondNorm W φ t < ⊤

/-- The estimates of the theorem for one test and one cap with the constant c. -/
structure EnergyBounds (D : Data S) (W : Window S) (c η : ℝ) (φ : W.J × Space → 𝕜) (s : W.J) :
    Prop where
  first : D.firstNorm W φ ≤
    ENNReal.ofReal c * (D.Z₀ W φ s + D.normalNorm W φ s + D.sourceMixed W φ)
  commutator : D.commTotal W φ ≤ ENNReal.ofReal (c * η) * (D.Y W φ + D.Z W φ) +
    ENNReal.ofReal c * D.accTotal W φ
  preliminary : D.Y W φ ≤ ENNReal.ofReal c * (D.D₂ W φ s + D.JF W φ) +
    ENNReal.ofReal (c * η) * (D.Y W φ + D.Z W φ + D.Z₀ W φ s) + ENNReal.ofReal c * D.accTotal W φ
  transport : D.Z W φ ≤ ENNReal.ofReal c * (D.Z₀ W φ s + D.Y W φ)
  homogeneous : D.Y W φ ≤
      ENNReal.ofReal c * (D.D₂ W φ s + D.JF W φ + ENNReal.ofReal η * D.Z₀ W φ s) ∧
    D.Z W φ ≤ ENNReal.ofReal c * (D.Z₀ W φ s + D.D₂ W φ s + D.JF W φ)
  homogeneous_time : D.Y W φ ≤
      ENNReal.ofReal c * (D.D₂ W φ s + D.BF W φ + ENNReal.ofReal η * D.Z₀ W φ s) ∧
    D.Z W φ ≤ ENNReal.ofReal c * (D.Z₀ W φ s + D.D₂ W φ s + D.BF W φ)
  inhomogeneous : D.Y W φ ≤ ENNReal.ofReal c * (D.D₂ W φ s + D.JF W φ +
    ENNReal.ofReal η * D.Z₀ W φ s + ENNReal.ofReal η * D.sourceTotal W φ)

theorem Parts.double {x x₁ x₂ y y₁ y₂ : ℝ≥0∞} (h : Parts x x₁ x₂) (k : Parts y y₁ y₂)
    (l₁ : x₁ ≤ y₁) (l₂ : x₂ ≤ y₂) : x ≤ 2 * y :=
  h.le.trans ((add_le_add (l₁.trans k.left) (l₂.trans k.right)).trans_eq (two_mul y).symm)

/-- The estimates on the parts give the estimates of the complex test with twice the constant. -/
theorem NormParts.bounds {D : Data S} {W : Window S} {c η : ℝ} {φ : W.J × Space → 𝕜}
    {φ₁ φ₂ : W.J × Space → ℝ} {s : W.J} (h : NormParts D W φ φ₁ φ₂)
    (h₁ : EnergyBounds D W c η φ₁ s) (h₂ : EnergyBounds D W c η φ₂ s) :
    EnergyBounds D W (2 * c) η φ s := by
  have e₁ : ENNReal.ofReal (2 * c) = 2 * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  have e₂ : ENNReal.ofReal (2 * c * η) = 2 * ENNReal.ofReal (c * η) := by
    rw [mul_assoc,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  constructor
  · rw [e₁,mul_assoc]
    exact h.first.double (((((h.Z₀ s).add (h.normal s)).add h.sourceMixed)).mul _) h₁.first h₂.first
  · rw [e₁,e₂,mul_assoc,mul_assoc,← mul_add]
    exact h.comm.double (((h.Y.add h.Z).mul _).add (h.acc.mul _)) h₁.commutator h₂.commutator
  · rw [e₁,e₂,mul_assoc,mul_assoc,mul_assoc,← mul_add,← mul_add]
    exact h.Y.double ((((h.D₂ s).add h.JF).mul _).add (((h.Y.add h.Z).add (h.Z₀ s)).mul _) |>.add
      (h.acc.mul _)) h₁.preliminary h₂.preliminary
  · rw [e₁,mul_assoc]
    exact h.Z.double (((h.Z₀ s).add h.Y).mul _) h₁.transport h₂.transport
  · rw [e₁,mul_assoc,mul_assoc]
    exact ⟨h.Y.double ((((h.D₂ s).add h.JF).add ((h.Z₀ s).mul _)).mul _) h₁.homogeneous.1
      h₂.homogeneous.1,h.Z.double ((((h.Z₀ s).add (h.D₂ s)).add h.JF).mul _) h₁.homogeneous.2
        h₂.homogeneous.2⟩
  · rw [e₁,mul_assoc,mul_assoc]
    exact ⟨h.Y.double ((((h.D₂ s).add h.BF).add ((h.Z₀ s).mul _)).mul _) h₁.homogeneous_time.1
      h₂.homogeneous_time.1,h.Z.double ((((h.Z₀ s).add (h.D₂ s)).add h.BF).mul _)
        h₁.homogeneous_time.2 h₂.homogeneous_time.2⟩
  · rw [e₁,mul_assoc]
    exact h.Y.double (((((h.D₂ s).add h.JF).add ((h.Z₀ s).mul _)).add (h.sourceTotal.mul _)).mul _)
      h₁.inhomogeneous h₂.inhomogeneous

theorem NormParts.finite {D : Data S} {W : Window S} {φ : W.J × Space → 𝕜}
    {φ₁ φ₂ : W.J × Space → ℝ} (h : NormParts D W φ φ₁ φ₂) (h₁ : FiniteNorms D W φ₁)
    (h₂ : FiniteNorms D W φ₂) : FiniteNorms D W φ where
  first := h.first.finite h₁.first h₂.first
  comm := h.comm.finite h₁.comm h₂.comm
  acc := h.acc.finite h₁.acc h₂.acc
  sourceMixed := h.sourceMixed.finite h₁.sourceMixed h₂.sourceMixed
  sourceTotal := h.sourceTotal.finite h₁.sourceTotal h₂.sourceTotal
  JF := h.JF.finite h₁.JF h₂.JF
  BF := h.BF.finite h₁.BF h₂.BF
  Y := h.Y.finite h₁.Y h₂.Y
  Z := h.Z.finite h₁.Z h₂.Z
  D₂ s := (h.D₂ s).finite (h₁.D₂ s) (h₂.D₂ s)
  Z₀ s := (h.Z₀ s).finite (h₁.Z₀ s) (h₂.Z₀ s)
  normal s := (h.normal s).finite (h₁.normal s) (h₂.normal s)
  hess t := (h.hess t).finite (h₁.hess t) (h₂.hess t)
  second t := (h.second t).finite (h₁.second t) (h₂.second t)

section Real

variable {D : Data S} {W : Window S} {K b β η : ℝ}

theorem firstNorm_real (f : W.J × Space → ℝ) : D.firstNorm W f = D.firstSide W f := by
  have h (H : Face D W) : H.norm 2 (herm H.rayLen f) = H.norm 2 (H.ray f) := by
    rw [H.length_ray.real]
    exact eLpNorm_norm (H.ray f)
  simp only [Data.firstNorm,Data.firstSide,Framed.gradNorm,Framed.normalNorm,herm_gradLen_real,
    (length_time (D.setting W)).real,(Face.length_screen _).real,h]

theorem commTotal_real (f : W.J × Space → ℝ) :
    D.commTotal W f = ∑ i : Fin 3, D.total W 2 (boxComm (D.setting W) f i) :=
  Finset.sum_congr rfl fun i _ => by
    rw [(length_comm (D.setting W) i).real]
    exact eLpNorm_norm (boxComm (D.setting W) f i)

theorem accTotal_real (f : W.J × Space → ℝ) :
    D.accTotal W f = D.total W 2 (lapseSecond (D.setting W) f) := by
  rw [Framed.accTotal,(length_acc (D.setting W)).real]

theorem sourceMixed_real (f : W.J × Space → ℝ) :
    D.sourceMixed W f = D.mixed W 1 2 ((D.setting W).box f) := by
  rw [Framed.sourceMixed,(length_box (D.setting W)).real]
  exact Framed.mixed_abs 1 2 _

/-- The volume and the slice norms of a length that vanishes off the differential support. -/
theorem IsLength.finite {a : (W.J × Space → ℝ) → W.J × Space → ℝ} (ha : IsLength A a)
    {f : W.J × Space → ℝ} (hf : Test A f)
    (hz : ∀ q, q ∉ differentialSupport A f → a f q = 0) :
    (⨆ t, D.norm W 2 (herm a f) t) < ⊤ ∧ D.total W 2 (herm a f) < ⊤ := by
  obtain ⟨R,hR⟩ := test_cylinder W hf
  rw [ha.real]
  exact ⟨D.iSup_norm_finite W (ha.continuous _ hf.smooth) (fun q hq => hz q (hR q hq)) 2,
    D.total_finite W (ha.continuous _ hf.smooth) (fun q hq => hz q (hR q hq)) 2⟩

variable {f : W.J × Space → ℝ} (hB : D.Balance W) (hD : D.Sections W K) (hS : D.Sobolev W K)
    (hc : D.Coefficients W b) (hm : D.Multiplier W β) (hK : 1 ≤ K)
    (hn : ∀ q, D.n W q ∈ Icc (1/2 : ℝ) 1) (hη : max b β ≤ η) (h₀ : η ≤ η₀ K) (hf : Test A f)
include hB hD hS hc hm hK hn hη h₀ hf

omit hD hS in
theorem first_real (s : W.J) : D.firstNorm W f ≤
    24 * (D.Z₀ W f s + D.normalNorm W f s + D.sourceMixed W f) := by
  have hη₀ : 0 ≤ η := hc.nonneg.trans ((le_max_left _ _).trans hη)
  have hs := (threshold_small hK hη₀ h₀).2
  have hbη : b ≤ η := (le_max_left _ _).trans hη
  have hβη : β ≤ η := (le_max_right _ _).trans hη
  rw [firstNorm_real,sourceMixed_real,Framed.Z₀,Framed.gradNorm,Framed.normalNorm,
    herm_gradLen_real,(length_time (D.setting W)).real]
  exact Data.first_energy hB (fun q => (hn q).2) hc hm (by linarith) hf s

/-- All norms of a real test are finite. -/
theorem finite_real_norms : FiniteNorms D W f := by
  obtain ⟨-,-,-,-,-,fY,fZ,f₀,fJ⟩ := Data.cap_balance D W hf hB
  have hF (q) (hq : q ∉ differentialSupport A f) : (D.setting W).box f q = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hq ((Atoms.box_support (D.setting W) hf).1 h)
  have h₁ := (length_box (D.setting W)).finite hf (D := D) fun q hq => by
    rw [boxLen,hF q hq,abs_zero]
  have h₂ := (length_acc (D.setting W)).finite hf (D := D) fun q hq => by
    rw [lapseSecond]
    refine mul_eq_zero_of_right _ (abs_eq_zero.mpr ?_)
    exact congrArg (fun L => L ((D.setting W).e 0 q))
      (Atoms.frame_derivative_zero (D.setting W) hq 0)
  have h₃ := (length_time (D.setting W)).finite hf (D := D) fun q hq => timeLen_zero _ hq
  have h₄ := (length_hess (D.setting W)).finite hf (D := D) fun q hq => hessLen_zero _ hq
  have h₅ := (length_second (D.setting W)).finite hf (D := D) fun q hq => secondLen_zero _ hq
  have fM : D.sourceMixed W f < ⊤ :=
    (Framed.timeNorm_le D.le_one fun t => le_iSup (fun t => D.norm W 2
      (herm (boxLen (D.setting W)) f) t) t).trans_lt h₁.1
  have fN (s : W.J) : D.normalNorm W f s < ⊤ := (le_iSup (fun t => D.norm W 2
    (herm (timeLen (D.setting W)) f) t) s).trans_lt h₃.1
  have fC : D.commTotal W f < ⊤ := by
    rw [commTotal_real]
    refine (Data.commutator hD hS hc hm hK hn hη h₀ hf).2.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨fY,fZ⟩),
        ENNReal.mul_lt_top (by norm_num) ?_⟩)
    rw [← accTotal_real]
    exact h₂.2
  let s : W.J := ⟨W.a,left_mem_Icc.mpr W.lt.le⟩
  exact {
    first := (first_real hB hc hm hK hn hη h₀ hf s).trans_lt (ENNReal.mul_lt_top
      (by norm_num) (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨(f₀ s).2,fN s⟩,fM⟩))
    comm := fC
    acc := h₂.2
    sourceMixed := fM
    sourceTotal := h₁.2
    JF := fJ
    BF := (Data.forcing_compare hn hf.smooth).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fJ)
    Y := fY
    Z := fZ
    D₂ := fun s => (f₀ s).1
    Z₀ := fun s => (f₀ s).2
    normal := fN
    hess := fun t => (le_iSup (fun t => D.norm W 2 (herm (hessLen (D.setting W)) f) t)
      t).trans_lt h₄.1
    second := fun t => (le_iSup (fun t => D.norm W 2 (herm (secondLen (D.setting W)) f) t)
      t).trans_lt h₅.1 }

/-- The real estimates with the constant `50 C₁`. -/
theorem real_bounds (s : W.J) : EnergyBounds D W (50 * C₁ K) η f s := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hη₀ : 0 ≤ η := hc.nonneg.trans ((le_max_left _ _).trans hη)
  have hC : 10 ^ 4 ≤ C₁ K := by
    have := one_le_pow₀ (n := 2) hK
    unfold C₁
    linarith
  have hC₀ : 0 ≤ C₁ K := le_trans (by norm_num) hC
  obtain ⟨p₁,p₂,p₃⟩ := Data.preliminary hB hD hS hc hm hK hn hη h₀ hf s
  have p₄ := Data.forcing_compare (D := D) (W := W) hn hf.smooth
  have p₅ := Data.commutator hD hS hc hm hK hn hη h₀ hf
  have hs := threshold_small hK hη₀ h₀
  have hKb : K * b ≤ K * η := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hη) hK₀
  have p₆ := Data.transport hS hc hK (fun q => (hn q).2) (by linarith) hf s
  have hl : √(2 * (W.b - W.a)) ≤ 3/2 := by
    have h₁ := (W.sub (left_mem_Icc.mpr W.lt.le)).1
    have h₂ := (W.sub (right_mem_Icc.mpr W.lt.le)).2
    have h₃ := D.le_one
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have p₇ : D.BF W f ≤ ENNReal.ofReal (3/2) * D.JF W f :=
    p₄.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _)
  have e₁ {c d : ℝ} (h : c ≤ d) (x : ℝ≥0∞) : ENNReal.ofReal c * x ≤ ENNReal.ofReal d * x :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal h) x
  have e₂ (n : ℕ) [n.AtLeastTwo] (h : (OfNat.ofNat n : ℝ) ≤ 50 * C₁ K) :
      (OfNat.ofNat n : ℝ≥0∞) ≤ ENNReal.ofReal (50 * C₁ K) := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal h
  have h32 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (3/2) := ENNReal.one_le_ofReal.mpr (by norm_num)
  have q {c : ℝ} (hc₀ : 0 ≤ c) (h : c * (3/2) ≤ 50 * C₁ K) (x w : ℝ≥0∞) :
      ENNReal.ofReal c * (x + D.BF W f + w) ≤ ENNReal.ofReal (50 * C₁ K) * (x + D.JF W f + w) := by
    refine le_trans ?_ (e₁ h _)
    rw [ENNReal.ofReal_mul hc₀,mul_assoc,mul_add (ENNReal.ofReal (3/2)),
      mul_add (ENNReal.ofReal (3/2))]
    exact mul_le_mul_right (add_le_add (add_le_add (le_mul_of_one_le_left' h32) p₇)
      (le_mul_of_one_le_left' h32)) _
  have hη' : C₁ K * η ≤ 50 * C₁ K * η := mul_le_mul_of_nonneg_right (by linarith) hη₀
  have hy : D.Y W f ≤ ENNReal.ofReal (50 * C₁ K) *
      (D.D₂ W f s + D.JF W f + ENNReal.ofReal η * D.Z₀ W f s) :=
    p₂.trans (q (by linarith) (by linarith) _ _)
  have hq := q hC₀ (by linarith) (D.D₂ W f s) 0
  rw [add_zero,add_zero] at hq
  have hz := q (c := 20 * C₁ K) (by linarith) (by linarith) (D.Z₀ W f s + D.D₂ W f s) 0
  rw [add_zero,add_zero] at hz
  refine ⟨(first_real hB hc hm hK hn hη h₀ hf s).trans (mul_le_mul_left
    (e₂ 24 (by linarith)) _),?_,?_,?_,⟨hy,p₃.trans hz⟩,⟨p₂.trans (e₁ (by linarith) _),
      p₃.trans (e₁ (by linarith) _)⟩,hy.trans (mul_le_mul_right le_self_add _)⟩
  · rw [commTotal_real,accTotal_real]
    refine p₅.2.trans (add_le_add (e₁ ?_ _) (mul_le_mul_left (e₂ 6 (by linarith)) _))
    refine mul_le_mul_of_nonneg_right ?_ hη₀
    unfold C₁
    nlinarith [sq_nonneg K]
  · refine (p₁.trans_eq (mul_add _ _ _)).trans ((add_le_add hq ?_).trans le_self_add)
    rw [← mul_assoc,← ENNReal.ofReal_mul hC₀]
    exact e₁ hη' _
  · refine p₆.trans ((add_le_add (mul_le_mul_left (e₂ 2 (by linarith)) _)
      (mul_le_mul_left (e₂ 3 (by linarith)) _)).trans_eq (mul_add _ _ _).symm)

end Real

/-- The comparison of the two Hessians on a slice, by the squared identities. -/
theorem NormParts.comparison {D : Data S} {W : Window S} {K b : ℝ} {φ : W.J × Space → 𝕜}
    (h : NormParts D W φ (fun q => RCLike.re (φ q)) (fun q => RCLike.im (φ q)))
    (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hb : K * b ≤ 1/2) (hφ : Tests A φ) (t : W.J) :
    2⁻¹ * D.hessNorm W φ t ≤ D.secondNorm W φ t ∧
      D.secondNorm W φ t ≤ 2 * D.hessNorm W φ t := by
  have hr {f : W.J × Space → ℝ} (hf : Test A f) : D.hessNorm W f t ≤ 2 * D.secondNorm W f t ∧
      D.secondNorm W f t ≤ 2 * D.hessNorm W f t := by
    have h₁ := Framed.hessian_bounds hf.smooth (test_slice hf t) hS hc hb
    rw [Framed.hessNorm,Framed.secondNorm,herm_hessLen_real,herm_secondLen_real]
    exact ⟨h₁.1,h₁.2.1⟩
  obtain ⟨a₁,b₁⟩ := hr hφ.1
  obtain ⟨a₂,b₂⟩ := hr hφ.2
  have hq {x x₁ x₂ y y₁ y₂ : ℝ≥0∞} (hx : x ^ 2 = x₁ ^ 2 + x₂ ^ 2) (hy : y ^ 2 = y₁ ^ 2 + y₂ ^ 2)
      (l₁ : x₁ ≤ 2 * y₁) (l₂ : x₂ ≤ 2 * y₂) : x ≤ 2 * y := by
    refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
    rw [hx,mul_pow,hy,mul_add,← mul_pow,← mul_pow]
    exact add_le_add (pow_le_pow_left' l₁ 2) (pow_le_pow_left' l₂ 2)
  refine ⟨?_,hq (h.second_square t) (h.hess_square t) b₁ b₂⟩
  refine (mul_le_mul_right (hq (h.hess_square t) (h.second_square t) a₁ a₂) _).trans_eq ?_
  rw [← mul_assoc,ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul]

/-- **Theorem** `st:bobo6:massless:energy`. The first two clauses are the multiplier bound on the
window with its boost form. The remaining clauses hold for every cap s and every real or complex
test, with constants that depend on K only. The forcing represents its class in the real and in
the complex gradient completion on every slice. -/
theorem massless_energy (𝕜 : Type*) [RCLike 𝕜] (D : Data S) (W : Window S) {lam K ε M η : ℝ}
    (hcut : D.Cut W lam K) (hB : D.Balance W) (hD : D.Sections W K) (hS : D.Sobolev W K)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hc : D.Coefficients W (K * (M * ε)))
    (hη : max (M ^ 2 * ε) (K * (M * ε)) ≤ η) (h₀ : η ≤ η₀ K)
    (hm : ∀ (α γ : Fin 4) (f : D.full.J × Space → ℝ), Test A f →
      D.total D.full 2 (D.contraction D.full α γ f) ≤
        ENNReal.ofReal (M ^ 2 * ε) * D.multiplierNorm D.full f) :
    (∀ f : W.J × Space → ℝ, Test A f →
      (∀ α γ : Fin 4, D.total W 2 (D.contraction W α γ f) ≤
        ENNReal.ofReal (M ^ 2 * ε) * D.multiplierNorm W f) ∧
      ∀ i : Fin 3, D.total W 2 (fun q => ∑ j : Fin 3, (D.setting W).k j i q *
        (D.setting W).d f q j) ≤ ENNReal.ofReal (M ^ 2 * ε) * D.multiplierNorm W f) ∧
    (∀ φ : W.J × Space → 𝕜, Tests A φ → FiniteNorms D W φ ∧
      (∀ s, EnergyBounds D W (100 * C₁ K) η φ s) ∧
      (∀ t, 2⁻¹ * D.hessNorm W φ t ≤ D.secondNorm W φ t ∧
        D.secondNorm W φ t ≤ 2 * D.hessNorm W φ t) ∧
      D.BF W φ ≤ ENNReal.ofReal √(2 * (W.b - W.a)) * D.JF W φ) ∧
    (∀ (f : W.J × Space → ℝ) (hf : Test A f) (t : W.J),
      ((testElement ℝ (D.forcing hf t)).value : Space → ℝ) =ᵐ[volume]
          (fun x => (D.setting W).box f (t,x)) ∧
        gradientSize (D.form W t) (testElement ℝ (D.forcing hf t)) =
          D.norm W 2 (herm (fun f => gradLen (D.setting W) ((D.setting W).box f)) f) t) ∧
    (∀ (φ : W.J × Space → ℂ) (hφ : Tests A φ) (t : W.J),
      ((testElement ℂ (D.complexForcing hφ t)).value : Space → ℂ) =ᵐ[volume]
          (fun x => complexBox (D.setting W) φ (t,x)) ∧
        gradientSize (D.form W t) (testElement ℂ (D.complexForcing hφ t)) =
          D.norm W 2 (herm (fun f => gradLen (D.setting W) ((D.setting W).box f)) φ) t) := by
  have hm' : D.Multiplier D.full (M ^ 2 * ε) := ⟨by positivity,hm⟩
  have hw := hm'.restrict W
  refine ⟨fun f hf => ⟨fun α γ => hw.bound α γ f hf,fun i => hm'.boost W i f hf⟩,
    fun φ hφ => ?_,fun f hf t => ?_,fun φ hφ t => ?_⟩
  rotate_left
  · have h := Framed.forcing_class hS hf t
    rw [herm_gradBox_real]
    exact ⟨h.1,h.2.2.1⟩
  · have h := Framed.complex_class hcut hS hφ t
    exact ⟨h.1,h.2.2.1⟩
  have hK := hcut.one_le
  have hη' : max (K * (M * ε)) (M ^ 2 * ε) ≤ η := (max_comm _ _).trans_le hη
  have hp := norm_parts D W hφ
  have hη₀ : 0 ≤ η := hc.nonneg.trans ((le_max_left _ _).trans hη')
  have hs := threshold_small hK hη₀ h₀
  have hKb : K * (K * (M * ε)) ≤ 1/2 := (mul_le_mul_of_nonneg_left
    ((le_max_left _ _).trans hη') (zero_le_one.trans hK)).trans (hs.1.trans (by norm_num))
  refine ⟨hp.finite (finite_real_norms hB hD hS hc hw hK hcut.lapse hη' h₀ hφ.1)
    (finite_real_norms hB hD hS hc hw hK hcut.lapse hη' h₀ hφ.2),fun s => ?_,fun t => ?_,?_⟩
  · have h := hp.bounds (real_bounds hB hD hS hc hw hK hcut.lapse hη' h₀ hφ.1 s)
      (real_bounds hB hD hS hc hw hK hcut.lapse hη' h₀ hφ.2 s)
    rwa [show 2 * (50 * C₁ K) = 100 * C₁ K by ring] at h
  · exact hp.comparison hS hc hKb hφ t
  · exact Framed.mixed_one hcut.lapse ((length_gradBox (D.setting W)).herm_continuous hφ)

end Curvature.ProductSlab
