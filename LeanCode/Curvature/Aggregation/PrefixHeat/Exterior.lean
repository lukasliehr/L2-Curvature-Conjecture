import Curvature.Aggregation.PrefixData.Domain
import Curvature.Aggregation.PrefixHeat.DerivedBounds
import Curvature.Aggregation.PrefixHeat.ExteriorOperators

/-!
# Exterior synthesis on the original labels

Lemma `st:fd147-3:exterior`. The constant `K_e` of the exterior field is fixed after fields (1)–(3)
of `D₀`. The bound `B_q` of the cutoff `1 - χ₀` and then the witnesses `η_op,C_E` of the exterior
lemma at `(K_e,R₀,R₁,B_q)` precede the multipliers, the product and the size. For sufficiently small
data in `D₀` the exterior field holds for `u_-`, so also for each signed prefix on the product, and
the exterior operators have the slice and the spacetime estimates.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix.Norms.Frobenius Topology
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Exterior.RoundJets (length)
open Initial.Annulus (Parameters)
open Initial.CapArea (Frame)
open Mixed (derivs)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (mixed_none)
open Optical.Lapse.FixedExterior
open Optical.NormalData (minus)
open Optical.PhaseSlab (flatVolume planeBasis size sliceVolume)
open Sobolev (MultiIndex axis)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace PrefixData

open PrefixHeat (exists_derived_bounds joint_space spatial_length)

/-- Steps 1 and 2 of `st:fd147-3:exterior`. The constant `K₀ ≥ K_e+√2` depends only on the choices
of fields (1)–(3). At every larger constant one sequence gives the exterior field for all phases
with the values of `u_-` on the closed slab. -/
theorem exists_exterior_constant (C : BaseChoices p) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    C.ext.par.K + √2 ≤ K₀ ∧ ∀ Ke, K₀ ≤ Ke → ∀ {μ : Multipliers C.low} {ε : ℝ}
      (X : Base.{u} C μ ε), X.record.q.η ≤ min 1 C.ηext → ∃ E : ℤ → ℝ,
        ∀ P : SpherePhase X.T.slab, (∀ (θ : Sphere) (q : ℝ × Space), q.1 ∈ Icc 0 X.S →
          P.phase θ q = X.T.u minus (q.1,q.2,θ)) →
            PhaseExterior P C.R₀ X.record.q.η Ke E := by
  let K := C.ext.par.K + √2
  have hK : 0 ≤ K := add_nonneg (zero_le_one.trans C.ext.par.size) (Real.sqrt_nonneg _)
  have hC : 0 ≤ C.ext.C 6 := (C.ext.positive 6 (by norm_num)).le
  have hB : 0 ≤ C.ext.coef 4 := (C.ext.coefficients.positive 4).le
  obtain ⟨K₁,h1,hd⟩ := exists_derived_bounds C.ext.par.ellipticity (mul_nonneg hC hK)
    (mul_nonneg hB hK)
  refine ⟨K + C.ext.C 6 + K₁,by linarith,by linarith,fun Ke hKe μ ε X hη => ?_⟩
  obtain ⟨e,h,E,hE,hs⟩ := X.exists_shell_bounds hη
  have hη₀ : 0 ≤ X.record.q.η := h.small.1
  have hη₁ : X.record.q.η ≤ 1 := h.small.2
  have hKe₀ : 0 ≤ Ke := by linarith
  have hC₆ : C.ext.C 6 ≤ Ke := by linarith
  have hK₁ : K₁ ≤ Ke := by linarith
  have hEle {j : ℤ} {x : Space} (hx : x ∈ outside C.R₀) (hj : x ∈ shell j) : E j ≤ K :=
    (hE.le (mul_nonneg hK hη₀) (shell_radius hx hj)).trans (mul_le_of_le_one_right hK hη₁)
  have hR : 0 ≤ C.R₀ := le_trans (by norm_num) (C.radii.1.1.trans C.radii.1.2)
  have hpos {x : Space} (hx : x ∈ outside C.R₀) : ∃ j, x ∈ shell j :=
    shell_exists (hR.trans_lt hx)
  -- the derived bounds at every exterior point
  have hD {t : ℝ} (ht : t ∈ Icc 0 X.S) {x : Space} (hx : x ∈ outside C.R₀) :
      PrefixHeat.DerivedBounds (X.flat h) K₁ t x := by
    obtain ⟨j,hj⟩ := hpos hx
    have hb := hs t ht j x hx hj
    have hr {a : ℝ} (ha : a ≤ 0) : C.ext.C 6 * ((2:ℝ)^j)^a * E j ≤ C.ext.C 6 * K :=
      mul_le_mul (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hb.one_le ha))
        (hEle hx hj) hb.nonneg hC
    refine hd (X.flat h) ht (fun θ b γ k hk => ?_) fun γ hγ =>
      (hb.metric γ hγ).trans (mul_le_mul_of_nonneg_left (hEle hx hj) hB)
    have h2 := hb.phase θ b γ k (by omega)
    have h3 : (0:ℝ) ≤ (∑ i, γ i : ℕ) := Nat.cast_nonneg _
    exact ⟨h2.1.2.trans (hr (by linarith)),h2.2.trans (hr (by linarith))⟩
  refine ⟨E,fun P hP => ?_⟩
  -- the fields of the phase in the exterior normal form
  have hρ {t : ℝ} (ht : t ∈ Icc 0 X.S) : remainderField P t = Exterior.Phase.rho (X.flat h) t :=
    X.flat_rho h hP ht
  have hb {t : ℝ} (ht : t ∈ Icc 0 X.S) (x : Space) (θ : Sphere) : P.b (t,x) θ =
      Exterior.Phase.lapse (X.flat h) t (x,θ) + 1 :=
    sub_eq_iff_eq_add.mp (congrFun (X.flat_b h hP ht) (x,θ))
  have hw {t : ℝ} (ht : t ∈ Icc 0 X.S) := X.flat_wave h hP ht
  have hg {t : ℝ} (ht : t ∈ Icc 0 X.S) (y : Space) := X.flat_metric h ht y
  have hn {t : ℝ} (ht : t ∈ Icc 0 X.S) (x : Space) (θ : Sphere) : normalList P (t,x) θ = _ :=
    X.flat_normal h hP ht x θ
  have hscale {j : ℤ} {x : Space} (hx : x ∈ outside C.R₀) (hj : x ∈ shell j) {t : ℝ}
      (ht : t ∈ Icc 0 X.S) (a : ℝ) :
      C.ext.C 6 * ((2:ℝ)^j)^a * E j ≤ Ke * ((2:ℝ)^j)^a * E j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₆ (by positivity))
      (hs t ht j x hx hj).nonneg
  exact {
    envelope := ⟨hE.nonneg,fun F hF => (hE.square F hF).trans (pow_le_pow_left₀
      (mul_nonneg hK hη₀) (mul_le_mul_of_nonneg_right (by linarith) hη₀) 2)⟩
    phase_le := fun t ht γ d _ _ hγ j x hx hj θ b => by
      rw [hρ ht]
      exact ((hs t ht j x hx hj).phase θ b γ d hγ).1.1.trans (hscale hx hj ht _)
    wave_space := fun t ht γ hγ j x hx hj θ => by
      have h2 : (fun y => SlabCalculus.box X.T.slab (P.phase θ) (t,y)) =
          fun y => Exterior.Phase.wave (X.flat h) t (y,θ) := funext fun y => congrFun (hw ht) (y,θ)
      have h3 : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (Exterior.Phase.wave (X.flat h) t) :=
        Exterior.Phase.smooth_wave _ (h.phase_maximal (X.phase_input e) le_rfl) ht
      rw [h2,← Real.norm_eq_abs,← spatial_length h3 x (planeBasis θ) γ]
      exact ((hs t ht j x hx hj).wave θ _ γ 0 (by simpa using hγ)).trans (hscale hx hj ht _)
    wave_angle := fun t ht d hd j x hx hj θ b => by
      rw [hw ht]
      have h2 := (hs t ht j x hx hj).wave θ b 0 d (by simpa using hd)
      simp only [Pi.zero_apply,Finset.sum_const_zero,Nat.cast_zero,sub_zero] at h2
      exact h2.trans (hscale hx hj ht _)
    metric_le := fun t ht γ hγ x hx => by
      have h2 := (hD ht hx).metric γ hγ
      simp only [hg ht] at h2
      exact ⟨h2.1.trans hK₁,h2.2.trans hK₁⟩
    lapse_space := fun t ht γ hγ x hx θ => by
      have h2 := (hD ht hx).space γ hγ θ
      simp only [hb ht,add_sub_cancel_right]
      exact ⟨h2.1.trans hK₁,h2.2.1.trans hK₁⟩
    normal_space := fun t ht γ hγ x hx θ => by
      have h2 := (hD ht hx).space γ hγ θ
      simp only [hn ht]
      exact h2.2.2.trans hK₁
    lapse_angle := fun t ht d hd x hx θ b => by
      have h2 := (hD ht hx).angle d hd θ b
      rw [mixed_none,mixed_none]
      simp only [hb ht,add_sub_cancel_right]
      exact ⟨h2.1.trans hK₁,h2.2.1.trans hK₁⟩
    normal_angle := fun t ht d hd x hx θ b => by
      have h2 := (hD ht hx).angle d hd θ b
      rw [mixed_none]
      simp only [hn ht]
      exact h2.2.2.trans hK₁ }

/-- The exterior cutoff `q_ext = 1 - χ₀`, independent of the time and the angle. -/
def BaseChoices.outerCutoff (C : BaseChoices p) (x : Space) : ℂ := ((1 - C.χ₀ x : ℝ) : ℂ)

/-- The cutoff is supported in `|x| ≥ 2R₁` and its derivatives through order four are bounded. The
number `B_q` depends only on the output cutoff. -/
theorem BaseChoices.exists_cutoff_bound (C : BaseChoices p) :
    ∃ Bq : ℝ, 1 ≤ Bq ∧ ExteriorCutoff (normalEnd C.R₀) Bq C.R₁ C.outerCutoff :=
  (C.signedChoices le_rfl ⟨1/8,1,1,1/4,1,⟨by norm_num,le_rfl⟩,⟨one_pos,le_rfl⟩,le_rfl,
    ⟨by norm_num,le_rfl⟩,le_rfl⟩).exists_outer_bound

/-- The scalar factor of the exterior operators is `(1 - χ₀)cβ^m` with `c = □_g u_-` and
`β = b - 1`. -/
theorem Base.exterior_symbol {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C μ ε) (m : ℕ) (x : ℝ × Space) (θ : Sphere) :
    scalarSymbol X.T.slab X.phase.u C.outerCutoff m x θ =
      (((1 - C.χ₀ x.2) * X.wave x θ * X.defect x θ ^ m : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  rfl

/-- The conclusions of `st:fd147-3:exterior` on a product in `D₀` for the constants `K_e`, `B_q` and
the witnesses `η_op,C_E` of the exterior lemma. Here `κ = 1/64`. -/
structure ExteriorSynthesis {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) (Ke ηop CE : ℝ) : Prop where
  /-- The operator threshold of field (2) and the distance of the null lapse from one. -/
  small : 0 < X.record.q.η ∧ X.record.q.η ≤ min ratio ηop
  near : ∀ t ∈ Icc 0 X.S, ∀ x θ, |X.phase.b (t,x) θ - 1| ≤ ratio / 2
  /-- The exterior field with one dyadic sequence, for `u_-` and for every signed prefix on the
  product with the radius `R₀`, whichever branch it uses. -/
  field : ∃ E : ℤ → ℝ, PhaseExterior X.phase C.R₀ X.record.q.η Ke E ∧
    ∀ {Q : PrefixChoices p}, Q.R₀ = C.R₀ → ∀ Z : SignedPrefix Q X.S X.record.q.η,
      Z.datum = X.T → Z.ExteriorField Ke E
  /-- The integrals for `(1 - χ₀)cβ^mN^{⊗r}`, `r ∈ {0,1}`. One integral is used at all times. -/
  operators : ∀ (m : ℕ) {r : ℕ}, r ≤ 1 → ∀ {s₀ s₁ : ℝ}, 0 < s₀ → s₀ ≤ s₁ → ∀ {f : Space → ℂ},
    Measurable f → (∀ ξ, f ξ ≠ 0 → s₀ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ s₁) → MemLp f 2 volume →
    let U := operator X.T.slab X.phase.u C.outerCutoff m r f
    (∀ x : ℝ × Space, x.1 ∈ Icc 0 X.S → Integrable (integrand (fun θ => X.phase.u (x.1,x.2,θ))
      (symbol X.T.slab X.phase.u C.outerCutoff m r x) f)) ∧
    BorelSection (Time.Domain.closedInterval X.T.pos) U ∧
    (∀ x : ℝ × Space, ‖x.2‖ < C.R → U x = 0) ∧
    (∀ t ∈ Icc 0 X.S, eLpNorm (fun x => size X.T.slab (t,x) (U (t,x))) 2
      (sliceVolume X.T.slab t) ≤
        ENNReal.ofReal (CE * X.record.q.η * ratio^m) * eLpNorm f 2 volume) ∧
    eLpNorm (fun x => size X.T.slab x (U x)) 2 (flatVolume X.T.slab) ≤
      ENNReal.ofReal (CE * X.record.q.η * ratio^m) * eLpNorm f 2 volume

/-- **Lemma** `st:fd147-3:exterior`. After the choices of `D₀` there is a constant `K₀ ≥ K_e+√2`.
At every larger `K_e` and every bound `B_q` of the cutoff, the exterior lemma has witnesses
`η_op,C_E`. For all witnesses the exterior field and the two estimates hold for sufficiently small
inputs of `D₀`. -/
theorem exists_exterior (C : DomainChoices p) :
    (∃ Bq : ℝ, 1 ≤ Bq ∧ ExteriorCutoff (normalEnd C.R₀) Bq C.R₁ C.outerCutoff) ∧
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ C.ext.par.K + √2 ≤ K₀ ∧ ∀ Ke, K₀ ≤ Ke → ∀ Bq : ℝ, 1 ≤ Bq →
      ExteriorCutoff (normalEnd C.R₀) Bq C.R₁ C.outerCutoff →
        (∃ ηop CE : ℝ, ExteriorWitness Ke C.R₀ C.R₁ Bq ηop CE) ∧
        ∀ ηop CE : ℝ, ExteriorWitness Ke C.R₀ C.R₁ Bq ηop CE →
          C.Small.{u} fun X _ => ExteriorSynthesis X Ke ηop CE := by
  obtain ⟨K₀,h1,h2,h⟩ := exists_exterior_constant.{u} C.toBaseChoices
  have hR : 1 ≤ C.R₀ := le_trans (by norm_num) (C.radii.1.1.trans C.radii.1.2)
  refine ⟨C.exists_cutoff_bound,K₀,h1,h2,fun Ke hKe Bq hBq hq =>
    ⟨exists_exteriorWitness (h1.trans hKe) hR C.lt_R₁ hBq,fun ηop CE W => ?_⟩⟩
  have hc : 0 < C.Cbr := zero_lt_one.trans_le C.one_le_Cbr
  have hr : (0:ℝ) < ratio := by norm_num [ratio]
  refine ⟨min (1/64) (min (min 1 C.ηext) (min ηop (ratio / 2 / C.Cbr))),
    ⟨lt_min (by norm_num) (lt_min (lt_min one_pos C.ext_thresholds.1)
      (lt_min W.threshold (by positivity))),min_le_left _ _⟩,fun {μ ε} X D hX => ?_⟩
  obtain ⟨hX₁,hX₂⟩ := le_min_iff.mp hX
  obtain ⟨hX₂,hX₃⟩ := le_min_iff.mp hX₂
  obtain ⟨hX₃,hX₄⟩ := le_min_iff.mp hX₃
  have h0 : 0 < X.record.q.η := (X.record.q.sizes X.record.unit).η_mem.1
  have hs : X.record.q.η ≤ min ratio ηop := le_min (hX₁.trans_eq (by norm_num [ratio])) hX₃
  have hb : ∀ t ∈ Icc 0 X.S, ∀ x θ, |X.phase.b (t,x) θ - 1| ≤ ratio / 2 := fun t ht x θ => by
    have h3 := D.minus_scalars (q := (t,x)) ht θ
    have h4 : |X.defect (t,x) θ| ≤ C.Cbr * X.record.q.η :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans h3
    exact h4.trans ((le_div_iff₀' hc).mp hX₄)
  obtain ⟨E,hE⟩ := h Ke hKe X hX₂
  have hP := hE X.phase fun θ q _ => congrFun X.phase_function (q.1,q.2,θ)
  refine ⟨⟨h0,hs⟩,hb,⟨E,hP,fun {Q} hQ Z hZ => ?_⟩,fun m r hr s₀ s₁ hs₀ hs₁ f hf hsupp hf₂ => ?_⟩
  · obtain ⟨q,cap,threshold,T,lapse,initial,compared,σ,charts,near,size,system⟩ := Z
    obtain rfl : T = X.T := hZ
    refine PhaseExterior.signed ?_
    rw [hQ]
    exact hE _ fun θ q hq => X.increasing_eq σ hq θ
  · rw [show C.R = 2 * C.R₁ from C.output]
    exact hP.operators hb X.T.le_one W h0 hs hq m hr hs₀ hs₁ hf hsupp hf₂

end PrefixData

end Curvature.Aggregation
