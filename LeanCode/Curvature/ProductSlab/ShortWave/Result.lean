import Curvature.ProductSlab.ShortWave.Constants
import Curvature.ProductSlab.ShortWave.Energy
import Curvature.ProductSlab.ShortWave.Formula
import Curvature.ProductSlab.ShortWave.Source

/-!
# Graph energy and signed atoms for smooth entries

Theorem `st:a25-short-atoms:wave`. The path of a smooth real entry over a closed interval I of the
prefix is the completed wave from its left state and its source. The common chart bounds its energy
by the left norm and the source, the cap series is its signed formula with one Borel time version
of the corrected source, and the paired births bound its gradient in `L²(I;L⁷)`. The constant
depends only on `K`, `C_f`, `C_S`, `N_n`, `C_I'`, `C_U` and `K_band`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Distributions LineDeriv Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Atoms.Radial (product transform)
open FixedPhase (atomConstant capLabels pairedInput_rep)
open Impulse (ShortChart ShortData component mask masked multiply shrink velocityPair windowIn
  windowLeft)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Graph HomOne ofFunction sizeTwo sizeZ)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {D : Data S} {Λ K ε M η N : ℝ} {h : ShortChart D Λ K ε M η N} {C_S Kb : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [SeparableSpace X]

/-- The state of a path on the prefix at the left end of I. -/
abbrev leftOf {θ : Ioc (0:ℝ) 1} (I : Window S) (y : C(Icc 0 S, Graph θ)) : Graph θ :=
  y (windowIn I (windowLeft I))

/-- The conclusions of Theorem `st:a25-short-atoms:wave` on the closed interval `I = [a,b]` for one
strongly measurable version g of the corrected source on the time line. The state is
`z = (φ,Tφ)(a)` and the source is `F = □φ|_I`. The coefficients are `h_in = P.initial I z` and
`h_s = P.impulse.birth g s`. -/
structure EntryWave (P : ShortData h C_S Kb X) (φ : D.full.J × Space → ℝ)
    (y : C(Icc 0 S, Graph (chartWeight η))) (F : HomForcing 0 S) (I : Window S)
    (g : ℝ → HomOne) : Prop where
  /-- The bound of `𝓔(φ;I) + ‖dφ‖_{L²(I;L⁷)} + P(φ;I)` by `C(‖z‖_{*,a} + √ℓ‖dF‖_{L²(dV;I)})`, and
  the same with `∫_I ‖dF(s)‖_{2,s}ds`. -/
  estimate : ∀ B ∈ ({ENNReal.ofReal √(I.b - I.a) *
        D.total I 2 (gradLen (D.setting I) ((D.setting I).box (D.over I φ))),
      D.mixed I 1 2 (gradLen (D.setting I) ((D.setting I).box (D.over I φ)))} : Set ℝ≥0∞),
    D.entryEnergy I φ + D.mixed I 2 7 (gradLen (D.setting I) (D.over I φ)) +
        ENNReal.ofReal (P.signedBudget I (leftOf I y) g) ≤
      ENNReal.ofReal (shortWaveConstant K Kb P.C_i P.M_n) *
        (ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) (leftOf I y)) + B)
  /-- The path is the completed wave from `(z,F)`. Its norm Y has classical derivatives at the caps
  and on every face, and `Y ≤ C_f(‖z‖_{*,a} + ‖F‖)`. -/
  wave : y.comp (windowIn I) = P.solution I (leftOf I y) (shrink I.sub F) ∧
    D.pathY I (y.comp (windowIn I)) = D.Y I (D.over I φ) ∧
    D.Y I (D.over I φ) ≤ ENNReal.ofReal (chartConstant K) *
      (ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) (leftOf I y)) +
        D.total I 2 (gradLen (D.setting I) ((D.setting I).box (D.over I φ))))
  /-- The coefficients are strongly measurable in W with finite budget. The extension of the wave to
  the prefix has the paired birth representation with the same budget. -/
  series : P.CapSeries I (leftOf I y) (shrink I.sub F) g
  /-- The coefficients are `λ⁻¹` times the sign entries of `h_in` and `h_s`. -/
  coefficients : ∀ σ : Sign, (P.signed I (leftOf I y) g (.inl σ)).rep =ᵐ[volume]
      (fun ξ => (‖ξ‖:ℂ)⁻¹ * component (P.impulse.spectral (P.initial I (leftOf I y)) ξ) σ) ∧
    ∀ s : Icc I.a I.b, (P.signed I (leftOf I y) g ((capLabels I).tagged σ s)).rep =ᵐ[volume]
      fun ξ => (‖ξ‖:ℂ)⁻¹ * component (P.impulse.spectral (P.impulse.birth g s) ξ) σ
  /-- The radial transforms of the coefficients have a joint Borel representative. -/
  representative : ∃ G : (capLabels I).Γ × (Sphere × ℝ) → ℂ, Measurable G ∧
    ∀ᵐ γ ∂(capLabels I).ν, transform (P.signed I (leftOf I y) g γ) =ᵐ[product] fun x => G (γ,x)
  /-- The formula for `e_μφ`, `0 ≤ μ ≤ 3`, with one joint radial representative. -/
  formula : ∀ G : (capLabels I).Γ × (Sphere × ℝ) → ℂ, Measurable G →
    (∀ᵐ γ ∂(capLabels I).ν, transform (P.signed I (leftOf I y) g γ) =ᵐ[product]
      fun x => G (γ,x)) → BranchFormula h I φ G
  /-- The spatial formula is signed derivative data on the cut. -/
  signed : ∃ Q : Recovery.SignedData h.signedPhases (D.vol D.full)
      (fun i q => (D.setting D.full).e i.succ q) (Icc 0 S) (Icc I.a I.b) φ,
    Q.labels = capLabels I ∧ Q.budget = P.signedBudget I (leftOf I y) g
  /-- `(φ,Tφ)(t) = A(t)h_in + ∫_I 1_{t ≥ s}A(t)h_s ds` on I. -/
  graph : ∀ t : Icc I.a I.b, Integrable (fun s => mask ℂ s t •
      P.impulse.A (windowIn I t) (P.impulse.birth g s)) (stripTime I.a I.b) ∧
    y (windowIn I t) = P.impulse.A (windowIn I t) (P.initial I (leftOf I y)) +
      ∫ s, mask ℂ s t • P.impulse.A (windowIn I t) (P.impulse.birth g s) ∂stripTime I.a I.b
  /-- `h_s = A(s)⁻¹(0,-n(s)g(s))`, and `(0,-n(s)g(s))` is the uncut pair at its birth. -/
  births : ∀ s (hs : s ∈ Icc I.a I.b),
    P.impulse.birth g s = (P.impulse.A ⟨s,I.sub hs⟩).inverse (velocityPair (chartWeight η)
      (-(multiply ℂ ℂ (fun x => h.slab.n (s,x)) (g s)))) ∧
    P.impulse.A ⟨s,I.sub hs⟩ (P.impulse.birth g s) =
      velocityPair (chartWeight η) (-(multiply ℂ ℂ (fun x => h.slab.n (s,x)) (g s)))
  /-- The weak time derivative of the cut position is `1_{t ≥ s}nTPh_s` on the interior of I. -/
  weak_time : ∀ᵐ s ∂stripTime I.a I.b, (∂_{direction (d := 3) 0} (stripDist I.a I.b fun t x =>
      mask ℂ s t • graphPosition h.slab.lt.le (P.impulse.path (P.impulse.birth g s)) t x) :
        𝓓'(openStrip I.a I.b, ℂ)) =
    stripDist I.a I.b fun t x => mask ℂ s t • h.slab.n (t,x) •
      graphVelocity h.slab.lt.le (P.impulse.path (P.impulse.birth g s)) t x
  /-- On the full interval φ has the paired birth representation by `h_in` and `h_s`. -/
  full : I.a = 0 → I.b = S → P.atoms.BirthRepresentation
    (ofFunction volume (openStrip 0 S) (lift φ)) (P.pairs I (leftOf I y) g)

namespace Entry

variable {P : ShortData h C_S Kb X} {φ : D.full.J × Space → ℝ}
  {y : C(Icc 0 S, Graph (chartWeight η))} {F : HomForcing 0 S} (H : Entry D.toFramed φ y F)
  {I : Window S} {g : ℝ → HomOne}
include H

/-- On the full interval the extension of the completed wave is the path of the entry. -/
theorem extension_full (he : g =ᵐ[stripTime I.a I.b] P.corrected I (leftOf I y,shrink I.sub F))
    (ha : I.a = 0) (hb : I.b = S) : P.extension I (leftOf I y) g = y := by
  refine ContinuousMap.ext fun t => ?_
  have ht : t.val ∈ Icc I.a I.b := by
    rw [ha,hb]
    exact t.2
  exact congrArg (fun z : C(Icc I.a I.b, Graph (chartWeight η)) => z ⟨t.val,ht⟩) (H.extension_eq he)

/-- The three estimates with the stated constant. -/
theorem estimate (hg : StronglyMeasurable g)
    (he : g =ᵐ[stripTime I.a I.b] P.corrected I (leftOf I y,shrink I.sub F)) :
    ∀ B ∈ ({ENNReal.ofReal √(I.b - I.a) *
        D.total I 2 (gradLen (D.setting I) ((D.setting I).box (D.over I φ))),
      D.mixed I 1 2 (gradLen (D.setting I) ((D.setting I).box (D.over I φ)))} : Set ℝ≥0∞),
    D.entryEnergy I φ + D.mixed I 2 7 (gradLen (D.setting I) (D.over I φ)) +
        ENNReal.ofReal (P.signedBudget I (leftOf I y) g) ≤
      ENNReal.ofReal (shortWaveConstant K Kb P.C_i P.M_n) *
        (ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) (leftOf I y)) + B) := by
  have hc := h.chart
  have hC := P.capSeries _ _ hg he
  have hn := H.source_norms I
  have hcap : ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) (leftOf I y)) =
      sizeTwo (D.leaf I.a) (leftOf I y) +
        ENNReal.ofReal η * sizeZ (D.leaf I.a) (Graph.position (leftOf I y)) := P.cap_eq _ _
  have hE : D.entryEnergy I φ ≤ ENNReal.ofReal (entryConstant K) *
      (ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) (leftOf I y)) +
        D.homTime I (shrink I.sub F)) := by
    rw [hcap]
    exact ((H.energy hc I).2 _ (.inr rfl)).2
  have hX : D.mixed I 2 7 (gradLen (D.setting I) (D.over I φ)) ≤ ENNReal.ofReal (atomConstant Kb) *
      ENNReal.ofReal (P.signedBudget I (leftOf I y) g) := by
    rw [← ENNReal.ofReal_mul (atomConstant_nonneg Kb)]
    exact H.mixed_le hg he
  have hQ : ENNReal.ofReal (P.signedBudget I (leftOf I y) g) ≤ ENNReal.ofReal (2 * √2 * P.C_i) *
      (ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) (leftOf I y)) +
        ENNReal.ofReal P.M_n * D.homTime I (shrink I.sub F)) := by
    refine hC.budget.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h₁ := mul_nonneg (Real.sqrt_nonneg 2) P.C_i_nonneg
    nlinarith [(P.q_bounds I).2]
  have hb : D.homTime I (shrink I.sub F) ≤ ENNReal.ofReal √2 *
      (ENNReal.ofReal √(I.b - I.a) * D.homNorm I (shrink I.sub F)) := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg 2),← Real.sqrt_mul zero_le_two]
    exact (hc.restrict I.sub).1.time_le (shrink I.sub F)
  obtain ⟨t₁,t₂⟩ := source_terms P.one_le_M_n
    (c := ENNReal.ofReal (P.impulse.cap (windowIn I (windowLeft I)) (leftOf I y))) hb
  rw [← hn.1,← hn.2]
  rintro B (rfl | rfl)
  · exact wave_sum (entryConstant_nonneg hc.cut.one_le) P.C_i_nonneg (atomConstant_nonneg Kb)
      P.one_le_M_n hE hX hQ t₂
  · exact wave_sum (entryConstant_nonneg hc.cut.one_le) P.C_i_nonneg (atomConstant_nonneg Kb)
      P.one_le_M_n hE hX hQ t₁

/-- The conclusions hold for every strongly measurable version of the corrected source. -/
theorem entryWave (hg : StronglyMeasurable g)
    (he : g =ᵐ[stripTime I.a I.b] P.corrected I (leftOf I y,shrink I.sub F)) :
    EntryWave P φ y F I g := by
  have hs := (P.spectral_impulses I (P.corrected I (leftOf I y,shrink I.sub F))).2.2.1 g hg he
  have hC := P.capSeries _ _ hg he
  refine ⟨H.estimate hg he,⟨H.solution I P,(H.energy h.chart I).1,?_⟩,hC,fun σ => ⟨?_,fun s => ?_⟩,
    ?_,fun G hG hr => H.formula hg he hG hr,⟨H.signedData hg he,H.signedData_fields hg he⟩,
    fun t => ⟨(hs.2.2.2.2.1 t).1,?_⟩,hs.2.1,hs.2.2.2.2.2.2.2.2,fun ha hb => ?_⟩
  · rw [← (H.source_norms I).1]
    refine ((H.energy h.chart I).2 _ (.inl rfl)).1.trans_eq ?_
    exact congrArg (fun c => ENNReal.ofReal (chartConstant K) * (c + D.homNorm I (shrink I.sub F)))
      (P.cap_eq (windowIn I (windowLeft I)) (leftOf I y)).symm
  · exact pairedInput_rep P.impulse _ σ
  · exact pairedInput_rep P.impulse _ σ
  · obtain ⟨G,hG,hr⟩ := Recovery.SignedData.exists_representative hC.measurable
    exact ⟨G,hG,hr.mono fun γ h => h.symm⟩
  · refine (congrArg (fun z : C(Icc I.a I.b, Graph (chartWeight η)) => z t)
      (H.solution I P)).trans ?_
    exact congrArg (P.impulse.A (windowIn I t) (P.initial I (leftOf I y)) + ·)
      (hs.2.2.2.2.1 t).2
  · have hr := hC.representation
    rw [H.extension_full he ha hb] at hr
    have hp : RealPath D.toFramed D.full φ y := ⟨H.smooth,H.position,H.velocity⟩
    rwa [show stripDist 0 S (graphPosition h.slab.lt.le y) =
      ofFunction volume (openStrip 0 S) (lift φ) from hp.strip_dist] at hr

end Entry

/-- **Theorem** `st:a25-short-atoms:wave`. Let φ be a smooth real function on the prefix with
`(φ,Tφ) ∈ C([0,S];E_*)` and `□φ ∈ L²([0,S],dt;H)` in the `L⁶(dx)` realization of almost every slice.
For a closed interval `I = [a,b]` with `a < b` in `[0,S]` let `z = (φ,Tφ)(a)` and `F = □φ|_I`. All
`A(s)` are invertible, `h_in = A(a)⁻¹z`, the map `K_I` is a Bochner integral over the births for any
strongly measurable version of the source, and the corrected source is the unique solution of
`F̂ + K_IF̂ = F - (Rh_in)|_I`. It has a strongly measurable version on the time line, and the
estimates, the signed formula and the graph identity hold for each. -/
theorem short_wave (P : ShortData h C_S Kb X) {φ : D.full.J × Space → ℝ}
    {y : C(Icc 0 S, Graph (chartWeight η))} {F : HomForcing 0 S} (H : Entry D.toFramed φ y F)
    (I : Window S) :
    (∀ s : Icc (0:ℝ) S, (P.impulse.A s).IsInvertible) ∧
    P.initial I (leftOf I y) = (P.impulse.A (windowIn I (windowLeft I))).inverse (leftOf I y) ∧
    (∀ (G : HomForcing I.a I.b) (g : ℝ → HomOne), StronglyMeasurable g →
      g =ᵐ[stripTime I.a I.b] G →
      (∀ s (hs : s ∈ Icc I.a I.b), P.impulse.birth g s = (P.impulse.A ⟨s,I.sub hs⟩).inverse
        (velocityPair (chartWeight η) (-(multiply ℂ ℂ (fun x => h.slab.n (s,x)) (g s))))) ∧
      Integrable (fun s => masked ℂ id s (shrink I.sub (P.impulse.R (P.impulse.birth g s))))
        (stripTime I.a I.b) ∧
      P.impulse.impulseSource I G = ∫ s, masked ℂ id s
        (shrink I.sub (P.impulse.R (P.impulse.birth g s))) ∂stripTime I.a I.b) ∧
    (∀ G : HomForcing I.a I.b, G + P.impulse.impulseSource I G =
      shrink I.sub F - shrink I.sub (P.impulse.R (P.initial I (leftOf I y))) ↔
        G = P.corrected I (leftOf I y,shrink I.sub F)) ∧
    (∃ g, StronglyMeasurable g ∧
      g =ᵐ[stripTime I.a I.b] P.corrected I (leftOf I y,shrink I.sub F)) ∧
    ∀ g, StronglyMeasurable g →
      g =ᵐ[stripTime I.a I.b] P.corrected I (leftOf I y,shrink I.sub F) →
        EntryWave P φ y F I g :=
  ⟨P.impulse.inverse.1,rfl,fun G g hg he =>
    have hs := (P.spectral_impulses I G).2.2.1 g hg he
    ⟨fun s k => (hs.2.1 s k).1,hs.2.2.2.2.2.1⟩,
    (P.correction I _ _).1,(P.cap_series I _ _).1,fun _ hg he => H.entryWave hg he⟩

end Curvature.ProductSlab
