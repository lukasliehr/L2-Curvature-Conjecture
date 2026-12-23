import Curvature.Aggregation.CapTransfer.LastSlots
import Curvature.Aggregation.CapTransfer.OppositeProducts
import Curvature.Aggregation.CapTransfer.TestMajorants

/-!
# Opposite cap products for the two adjoints

Lemma `st:fd139-1:test-transport`. Two records of Definition `st:fm139-1:transport-data` on one
signed prefix have the same split, frequency, aperture and symbol `f = χ₀τ(b-1)^r`, and
`√Λ|ν-ν'| ≥ 1`. For `G_ϖ = Lf + ϖ d f`, `ϖ = 0,1`, the cap at the radial exponent `-1` is bounded in
`L²(dV)` by `C W_ν(m) Λ^{5/12}`. In either order the `L¹(dV)` norm of the product of the caps of `g`
and `T` is at most `C D_m D_{m'} E D √Λ(1+θΛ^t)` for the four rows of the table. The bounds hold
with the absolute second cap, and for the caps with the increment slots after the symbol and the
radial datum `v₁`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapTransfer
open FIO.Face (prefixSource source_derivative)
open Optical.NormalData (Event)
open TransportCap (Cap SliceFrame rank)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-- The hypotheses of `st:fd139-1:test-transport` for two caps on a prefix: two transport records
with one split `χ̂ = X° + Y°`, the common dyadic frequency and aperture, the own bounds on the faces
of both caps, the centre comparison and `√Λ|ν-ν'| ≥ 1`. Each cap has its own centre and weight, and
the annular data need not agree. -/
structure SignedPrefix.TestCaps (X : SignedPrefix C S η) {K Ksh : ℝ} (hX : X.ComparedAt K)
    (h₁ : 1 ≤ Ksh) (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh)
    (Xo Yo : Event → Sphere → Tensor Space 0 2) (A₀ C₀ K₁ : ℝ)
    (cap : Fin 2 → Cap (X.transportAt hX)) : Prop where
  record : ∀ i, (cap i).Physical (X.localizerAt h₁ hχ) Xo Yo A₀ C₀
  level : (cap 1).j = (cap 0).j
  aperture : (cap 1).c = (cap 0).c
  own : ∀ i, ∀ θ ∈ (cap i).cap, X.OwnFaces K₁ θ
  centres : eLpNorm (fun q => (X.transportAt hX).size q (Yo q (cap 0).ν - Yo q (cap 1).ν,0)) 6
    X.dV ≤ ENNReal.ofReal (K₁ * η * ‖((cap 0).ν : Space) - (cap 1).ν‖)
  separated : 1 ≤ √(cap 0).Λ * ‖((cap 0).ν : Space) - (cap 1).ν‖

namespace SignedPrefix.TestCaps

variable {X : SignedPrefix C S η} {K Ksh : ℝ} {hX : X.ComparedAt K} {h₁ : 1 ≤ Ksh}
    {hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh} {Xo Yo : Event → Sphere → Tensor Space 0 2}
    {A₀ C₀ K₁ : ℝ} {cap : Fin 2 → Cap (X.transportAt hX)}
    (h : X.TestCaps hX h₁ hχ Xo Yo A₀ C₀ K₁ cap)
include h

theorem frequency (i : Fin 2) : (cap i).Λ = (cap 0).Λ := by
  fin_cases i
  · rfl
  · change (cap 1).Λ = _
    rw [(cap 1).dyadic,(cap 0).dyadic,h.level]

theorem radius (i : Fin 2) : (cap i).c = (cap 0).c := by
  fin_cases i
  · rfl
  · exact h.aperture

/-- The two caps in either order. -/
theorem opposite (i : Fin 2) : OppositeCaps (cap i) (cap i.rev) (X.localizerAt h₁ hχ) Xo Yo A₀ C₀
    K₁ ‖((cap 0).ν : Space) - (cap 1).ν‖ := by
  have h0 : OppositeCaps (cap 0) (cap 1) (X.localizerAt h₁ hχ) Xo Yo A₀ C₀ K₁
      ‖((cap 0).ν : Space) - (cap 1).ν‖ :=
    ⟨h.record 0,h.record 1,h.frequency 1,h.aperture,h.centres,h.separated⟩
  fin_cases i
  · exact h0
  · exact h0.swap

omit h in
theorem weights (cap : Fin 2 → Cap (X.transportAt hX)) (i : Fin 2) :
    (cap i).γ * (cap i.rev).γ = (cap 0).γ * (cap 1).γ := by
  fin_cases i
  · rfl
  · exact mul_comm _ _

end SignedPrefix.TestCaps

private theorem collect {Ct C₂ M D D' e s γ γ' E x : ℝ} (hC : C₂ * M ≤ Ct) (hE : γ * γ' = E)
    (h0 : 0 ≤ D * D' * (e ^ 2 * E) * s * x) :
    C₂ * (D * e * γ * (D' * (M * (s * e)) * γ') * x) ≤ Ct * (D * D' * (e ^ 2 * E) * s * x) := by
  calc _ = C₂ * M * (D * D' * (e ^ 2 * (γ * γ')) * s * x) := by ring
    _ ≤ _ := by
      rw [hE]
      exact mul_le_mul_of_nonneg_right hC h0

/-- **The rows with the absolute second cap.** The constant is chosen after the choices of the
prefix and all fixed bounds, and before the base `A` and the aperture. The first conclusion is the
bound of `G_ϖ` and of its full spatial gradient on every face of both caps. In the products the
scalar `|T|` is the metric length of the symbol of the second cap, so every array of this length is
covered. -/
theorem test_products (C : PrefixChoices p) {Kf K Ksh A₀ C₀ K₁ : ℝ} (hKf : 1 ≤ Kf) (hK : 1 ≤ K)
    (h₁ : 1 ≤ Ksh) (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀)
    (hK₁ : 1 ≤ K₁) : ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ A : ℝ, K ≤ A → A₀ ≤ A →
    ∀ {S η : ℝ} {X : SignedPrefix C S η} {Raff : ℝ} (_ : X.FaceInput Kf Raff)
      (hX : X.ComparedAt K) {Xo Yo : Event → Sphere → Tensor Space 0 2}
      {cap : Fin 2 → Cap (X.transportAt hX)} (_ : X.TestCaps hX h₁ hχ Xo Yo A₀ C₀ K₁ cap)
      (r : ℕ), ∀ ϖ ∈ ({0,1} : Set ℝ),
      let D := rank A 1 (cap 0).c
      let θ := ‖((cap 0).ν : Space) - (cap 1).ν‖
      (∀ i, ∀ ω ∈ (cap i).cap, ∀ v, eLpNorm (fun q => prefixSource X r ϖ q ω) 3
          (X.faceMeasure v ω) + eLpNorm (X.opticalSlab.gradLength fun q => prefixSource X r ϖ q ω)
            (3/2) (X.faceMeasure v ω) ≤ ENNReal.ofReal (Ct * X.e r)) ∧
      ∀ (i : Fin 2) (e : SliceFrame X.datum.slab) (m m' : ℕ),
        eLpNorm ((cap i).signed e (-1) m (prefixSource X r ϖ)) 2 X.dV ≤
          ENNReal.ofReal (Ct * (D m * X.e r * (cap i).γ * (cap 0).Λ ^ (5 / 12 : ℝ))) ∧
        ∀ s : TestRow,
          (∀ᵐ q ∂X.dV, (cap i.rev).absolute (-1) m' (s.length X r) q < ⊤) ∧
          ∫⁻ q, ‖(cap i).signed e (-1) m (s.first X r ϖ) q‖ₑ *
              (cap i.rev).absolute (-1) m' (s.length X r) q ∂X.dV ≤
            ENNReal.ofReal (Ct * (D m * D m' * (X.e r ^ 2 * ((cap 0).γ * (cap 1).γ)) *
              s.factor η * (√(cap 0).Λ * (1 + θ * (cap 0).Λ ^ s.exponent)))) := by
  have hK₀ : 1 ≤ max K K₁ := hK.trans (le_max_left _ _)
  have h0 : 0 ≤ max K K₁ := zero_le_one.trans hK₀
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hK₁0 : 0 ≤ K₁ := zero_le_one.trans hK₁
  obtain ⟨c₁,hc₁,H₁⟩ := source_derivative C hKf hK₀
  obtain ⟨C₂,hC₂,H₂⟩ := frozen_derivative K Ksh A₀ C₀ hA₀ hC₀
  obtain ⟨C₃,hC₃,H₃⟩ := opposite_derivative K Ksh A₀ C₀ K₁ hA₀ hC₀ hK h₁ hK₁0
  obtain ⟨C₄,hC₄,H₄⟩ := opposite_plain K Ksh A₀ C₀ K₁ hA₀ hC₀ hK h₁ hK₁0
  have hM : 0 ≤ majorantFactor c₁ K (max K K₁) := majorantFactor_nonneg hc₁.le hK0 h0
  set M := majorantFactor c₁ K (max K K₁) with hMd
  have g₃ : 0 ≤ C₃ * M := mul_nonneg (zero_le_one.trans hC₃) hM
  have g₄ : 0 ≤ C₄ * M := mul_nonneg (zero_le_one.trans hC₄) hM
  refine ⟨c₁ + C₂ + C₃ * M + C₄ * M,by linarith,?_⟩
  intro A hKA hA S η X Raff hF hX Xo Yo cap h r ϖ hϖ D θ
  have hA0 : 0 ≤ A := hK0.trans hKA
  have he := (X.e_pos r).le
  have hη := X.size.1.le
  have hD (k : ℕ) : 0 ≤ D k := by
    change 0 ≤ rank A 1 (cap 0).c k
    have := (cap 0).pos
    rw [rank]
    positivity
  have hang (i : Fin 2) (ω : Sphere) (hω : ω ∈ (cap i).cap) :
      FIO.Face.AngleBounds X (max K K₁) ω :=
    (h.own i ω hω).angle_bounds fun q hq => (h.record i).first.trace q hq ω hω
  constructor
  · intro i ω hω v
    obtain ⟨h2,-⟩ := H₁ hF (cap i).cap_measurable (hang i)
    obtain ⟨Bf,-,-,-,h3⟩ := h2 r
    refine le_trans ?_ ((h3 ω hω v ϖ hϖ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) he)))
    exact add_le_add_left (le_add_of_nonneg_left zero_le) _
  intro i e m m'
  have hcap : capSize (cap i) A (X.e r) m = D m * X.e r * (cap i).γ := by
    change rank A 1 (cap i).c m * X.e r * (cap i).γ = _
    rw [h.radius i]
  have hγ := (cap i).γ_nonneg
  constructor
  · obtain ⟨R,V,-,-,-,-,-,-,h2⟩ := H₂ (X.transportAt hX) (cap i) (X.localizerAt h₁ hχ) Xo Yo
      (h.record i) A hKA hA r m ϖ hϖ e
    refine LE.le.trans h2 (ENNReal.ofReal_le_ofReal ?_)
    change C₂ * capSize (cap i) A (X.e r) m * (cap i).Λ ^ (5 / 12 : ℝ) ≤ _
    rw [hcap,h.frequency i,mul_assoc]
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (hD m) he) hγ)
      (Real.rpow_nonneg (cap 0).Λ_pos.le _)
  intro s
  obtain ⟨h2,h3⟩ := H₁ hF (cap i.rev).cap_measurable (hang i.rev)
  obtain ⟨Bf,b1,b2,b3,b4⟩ := h2 r
  have hf (q : Event) (hq : q.1 ∈ Icc 0 S) (ω : Sphere) (hω : ω ∈ (cap i.rev).cap) :
      |X.f r q ω| ≤ K * X.e r := (plain_symbol (h.record i.rev) r).2 q hq ω hω
  obtain ⟨B,m1,m2,m3⟩ := exists_majorant (cap i.rev) hF h0 hc₁.le (hang i.rev) hf b1 b2
    (fun q hq ω hω => ⟨(b3 q hq ω hω).1,(b3 q hq ω hω).2 0 (by simp)⟩)
    (fun ω hω v => (le_add_of_nonneg_right zero_le).trans ((le_add_of_nonneg_right zero_le).trans
      ((le_add_of_nonneg_right zero_le).trans (b4 ω hω v 0 (by simp)))))
    (fun ω hω v t ht => by
      have h4 := (h3 ω hω v).2 t ht
      have h5 := (le_add_of_nonneg_right zero_le).trans ((le_add_of_nonneg_right zero_le).trans h4)
      exact ⟨(le_add_of_nonneg_right zero_le).trans h5,(le_add_of_nonneg_left zero_le).trans h5⟩)
    s
  rw [← hMd] at m2
  have hs : 0 ≤ s.factor η := by
    cases s
    · exact zero_le_one
    · exact hη
    · exact hη
    · exact zero_le_one
  have hN : 0 ≤ M * (s.factor η * X.e r) := mul_nonneg hM (mul_nonneg hs he)
  have hcap' : capSize (cap i.rev) A (M * (s.factor η * X.e r)) m' =
      D m' * (M * (s.factor η * X.e r)) * (cap i.rev).γ := by
    change rank A 1 (cap i.rev).c m' * _ * (cap i.rev).γ = _
    rw [h.radius i.rev]
  have hx (t : ℝ) : 0 ≤ D m * D m' * (X.e r ^ 2 * ((cap 0).γ * (cap 1).γ)) * s.factor η *
      (√(cap 0).Λ * (1 + θ * (cap 0).Λ ^ t)) := by
    have h1 := (cap 0).γ_nonneg
    have h2 := (cap 1).γ_nonneg
    have h3 := hD m
    have h4 := hD m'
    have h5 : 0 ≤ (cap 0).Λ ^ t := Real.rpow_nonneg (cap 0).Λ_pos.le _
    have h6 : 0 ≤ θ := norm_nonneg _
    positivity
  have hd (h4 : s ≠ .rate) (h5 : s.first X r ϖ = prefixSource X r ϖ) (h6 : s.exponent = 5 / 12) :
      (∀ᵐ q ∂X.dV, (cap i.rev).absolute (-1) m' (s.length X r) q < ⊤) ∧
      ∫⁻ q, ‖(cap i).signed e (-1) m (s.first X r ϖ) q‖ₑ *
          (cap i.rev).absolute (-1) m' (s.length X r) q ∂X.dV ≤
        ENNReal.ofReal ((c₁ + C₂ + C₃ * M + C₄ * M) * (D m * D m' *
          (X.e r ^ 2 * ((cap 0).γ * (cap 1).γ)) * s.factor η *
            (√(cap 0).Λ * (1 + θ * (cap 0).Λ ^ s.exponent)))) := by
    obtain ⟨h7,h8⟩ := H₃ (h.opposite i) A hKA hA r m m' ϖ hϖ e m1 hN m2
      fun q hq ω hω => (m3 q hq ω hω).2.1 h4
    refine ⟨h7,?_⟩
    rw [h5,h6]
    refine LE.le.trans h8 (ENNReal.ofReal_le_ofReal ?_)
    change C₃ * (capSize (cap i) A (X.e r) m * _ * (√(cap i).Λ * (1 + θ * (cap i).Λ ^ _))) ≤ _
    rw [hcap,hcap',h.frequency i]
    exact collect (by linarith) (SignedPrefix.TestCaps.weights cap i) (hx _)
  cases s with
  | gradient => exact hd (fun h => nomatch h) rfl rfl
  | shear => exact hd (fun h => nomatch h) rfl rfl
  | turn => exact hd (fun h => nomatch h) rfl rfl
  | rate =>
    obtain ⟨h7,h8⟩ := H₄ (h.opposite i) A hKA hA r m m' e m1 hN m2
      fun q hq ω hω => ⟨(m3 q hq ω hω).1,(m3 q hq ω hω).2.2 rfl⟩
    refine ⟨h7,LE.le.trans h8 (ENNReal.ofReal_le_ofReal ?_)⟩
    change C₄ * (capSize (cap i) A (X.e r) m * _ * (√(cap i).Λ * (1 + θ * (cap i).Λ ^ _))) ≤ _
    rw [hcap,hcap',h.frequency i]
    exact collect (by linarith) (SignedPrefix.TestCaps.weights cap i) (hx _)

/-- A scalar symbol as an array without slots. -/
def CapTransfer.scalarSlots (f : Event → Sphere → ℝ) (q : Event) (θ : Sphere) :
    CapInputs.Slots 0 := WithLp.toLp 2 fun _ => (f q θ : ℂ)

/-- An array on the second cap whose length on the slab is at most `F` has a signed cap which is
bounded by the absolute cap of `F`. -/
theorem CapTransfer.signed_array {X : SignedPrefix C S η} {K : ℝ} {hX : X.ComparedAt K}
    (c : Cap (X.transportAt hX)) (e : SliceFrame X.datum.slab) (a : ℤ) (k : ℕ) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {T : Event → Sphere → W} {F : Event → Sphere → ℝ}
    {q : Event} (hq : q.1 ∈ Icc 0 S) (hT : ∀ θ ∈ c.cap, ‖T q θ‖ ≤ |F q θ|) :
    ‖(c.capData.operator e).signed a k T q‖ₑ ≤ c.absolute a k F q := by
  refine (TransportCap.Operator.signed_le (o := c.capData.operator e) q).trans ?_
  rw [absolute_array c e T hq]
  refine (c.absolute_scale (F' := F) (C := 1) fun θ hθ => ?_).trans_eq ?_
  · rw [one_mul,abs_of_nonneg (norm_nonneg _)]
    exact hT θ hθ
  · rw [ENNReal.ofReal_one,one_mul]

/-- **Lemma** `st:fd139-1:test-transport`. The constant is chosen after the choices of the prefix
and all fixed bounds, and before the base `A ≥ K, A₀` and the aperture. Here `D_k = (Ac_*)^k(1+k)⁴`,
`W_σ(k) = D_k e γ_σ`, `E = e²γ_νγ_ν'` and `θ = |ν-ν'|`. The order of the caps is the index `i`. The
rows of the table are the values of `TestRow`, with `T` as the array of its components in a frame.
The last two bounds are those for the caps with the increment slots after the symbol and the radial
datum `v₁ = (Λ/λ)h₀` on the annulus, zero elsewhere. -/
theorem test_transport (C : PrefixChoices p) {Kf K Ksh A₀ C₀ K₁ : ℝ} (hKf : 1 ≤ Kf) (hK : 1 ≤ K)
    (h₁ : 1 ≤ Ksh) (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ Ksh) (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀)
    (hK₁ : 1 ≤ K₁) : ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ A : ℝ, K ≤ A → A₀ ≤ A →
    ∀ {S η : ℝ} {X : SignedPrefix C S η} {Raff : ℝ} (_ : X.FaceInput Kf Raff)
      (hX : X.ComparedAt K) {Xo Yo : Event → Sphere → Tensor Space 0 2}
      {cap : Fin 2 → Cap (X.transportAt hX)} (_ : X.TestCaps hX h₁ hχ Xo Yo A₀ C₀ K₁ cap)
      (r : ℕ), ∀ ϖ ∈ ({0,1} : Set ℝ),
      let Λ := (cap 0).Λ
      let D := rank A 1 (cap 0).c
      let E := X.e r ^ 2 * ((cap 0).γ * (cap 1).γ)
      let θ := ‖((cap 0).ν : Space) - (cap 1).ν‖
      (∀ i, ∀ ω ∈ (cap i).cap, ∀ v, eLpNorm (fun q => prefixSource X r ϖ q ω) 3
          (X.faceMeasure v ω) + eLpNorm (X.opticalSlab.gradLength fun q => prefixSource X r ϖ q ω)
            (3/2) (X.faceMeasure v ω) ≤ ENNReal.ofReal (Ct * X.e r)) ∧
      ∀ (i : Fin 2) (e : SliceFrame X.datum.slab) (m m' : ℕ),
        eLpNorm ((cap i).signed e (-1) m (prefixSource X r ϖ)) 2 X.dV ≤
          ENNReal.ofReal (Ct * (D m * X.e r * (cap i).γ * Λ ^ (5 / 12 : ℝ))) ∧
        (∀ s : TestRow, ∫⁻ q, ‖(cap i).signed e (-1) m (s.first X r ϖ) q‖ₑ *
            ‖((cap i.rev).capData.operator e).signed (-1) m' (s.array X r e) q‖ₑ ∂X.dV ≤
          ENNReal.ofReal (Ct * (D m * D m' * E * s.factor η *
            (√Λ * (1 + θ * Λ ^ s.exponent))))) ∧
        eLpNorm (lastSigned (shiftCap (cap i)) e 0 m (scalarSlots (prefixSource X r ϖ))) 2 X.dV ≤
          ENNReal.ofReal (Ct * (D m * X.e r * (cap i).γ * Λ ^ (5 / 12 : ℝ))) ∧
        ∀ s : TestRow, ∫⁻ q, ‖lastSigned (shiftCap (cap i)) e 0 m
              (scalarSlots (s.first X r ϖ)) q‖ₑ *
            ‖lastSigned (shiftCap (cap i.rev)) e 0 m' (s.array X r e) q‖ₑ ∂X.dV ≤
          ENNReal.ofReal (Ct * (D m * D m' * E * s.factor η *
            (√Λ * (1 + θ * Λ ^ s.exponent)))) := by
  obtain ⟨Ct,hCt,H⟩ := test_products C hKf hK h₁ hχ hA₀ hC₀ hK₁
  refine ⟨Ct,hCt,fun A hKA hA S η X Raff hF hX Xo Yo cap h r ϖ hϖ => ?_⟩
  obtain ⟨h2,h3⟩ := H A hKA hA hF hX h r ϖ hϖ
  refine ⟨h2,fun i e m m' => ?_⟩
  obtain ⟨h4,h5⟩ := h3 i e m m'
  have h6 (s : TestRow) : ∫⁻ q, ‖(cap i).signed e (-1) m (s.first X r ϖ) q‖ₑ *
      ‖((cap i.rev).capData.operator e).signed (-1) m' (s.array X r e) q‖ₑ ∂X.dV ≤ _ :=
    (lintegral_mono_ae ((X.transportAt hX).ae_slab.mono fun q hq =>
      mul_le_mul_right (signed_array (cap i.rev) e (-1) m' hq fun θ _ =>
        (TestRow.array_norm hq e s θ).trans_le (le_abs_self _)) _)).trans (h5 s).2
  refine ⟨h4,h6,?_,fun s => ?_⟩
  · refine (eLpNorm_congr_enorm_ae (.of_forall fun q => ?_)).trans_le h4
    exact lastSigned_scalar (ι := Fin 0 → Fin 3) (cap i) e m _ q
  · refine (lintegral_congr fun q => ?_).trans_le (h6 s)
    exact congrArg₂ (· * ·) (lastSigned_scalar (ι := Fin 0 → Fin 3) (cap i) e m _ q)
      (lastSigned_norm (cap i.rev) e m' (s.array X r e) q)

end Curvature.Aggregation
