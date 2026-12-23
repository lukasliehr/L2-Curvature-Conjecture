import Curvature.Strategy.Provisional.AngularCharts.Ordinary
import Curvature.Strategy.Provisional.Bootstrap.Caps
import Curvature.Strategy.Provisional.Bootstrap.Improvement

/-!
# The choice of the constants

Step 1 of `st:fd152-4:bootstrap`. The cap constant C, the constants `D,C_o,C_ℓ` at `(d₀,K₀)` of the
angular chart lemma, the frame constant `K_f`, the constant `K_sh` of the sharp prefix and `C_*` of
the sharp estimates at `K_sh` are taken one after the other. All of them precede the datum, the
prefix and its qualitative bounds. If the two controlling rows of a prefix are at most
`h`, its broad bounds hold at `(K₀,h)`, and the angular chart lemma gives the hypotheses of the
improvement.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (one_le_prefixConstant prefixConstant)
open Optical
open Optical.NormalData (Event Sign)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d₀ : ℝ}

/-- The properties of the constants on arbitrary prefix inputs with a normal record at `d₀` and a
qualitative record. The cap bounds hold with C, and the second row at time zero is at most `C_brη`.
If the sum of the first two rows at the end of the prefix is at most `h`, all three rows are at most
`C_brη` and the outputs of the lemma hold on the prefix. -/
structure BootstrapConstants.Improves (k : BootstrapConstants d₀) (P : Choices p) : Prop where
  caps : ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S d : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (N : NormalRecord I d₀) (R : I.Qualitative N.comparison),
      z.η ≤ k.threshold → CapBounds R.toLabelCharts P.seed.heat D.d.η.toReal k.initial ∧
        I.runningRow 1 0 ≤ ENNReal.ofReal (k.broad * z.η)
  improve : ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S d : ℝ} {z : Sizes}
    (I : Inputs P D hs S d z) (N : NormalRecord I d₀) (R : I.Qualitative N.comparison) {h : ℝ},
      0 < h → h ≤ k.size → z.η ≤ k.threshold → 4 * k.broad * z.η ≤ h →
        I.runningRow 0 S + I.runningRow 1 S ≤ ENNReal.ofReal h →
          (∀ i, I.runningRow i S ≤ ENNReal.ofReal (k.broad * z.η)) ∧ PrefixBootstrap k h I N R

/-- **Step 1 of** `st:fd152-4:bootstrap`. For the fixed preparation, `d₀ ∈ (0,1]`, `K₀ ≥ 1` and the
witnesses of the angular cap bounds there are constants with the two properties above. The threshold
for `η` can be taken below any given positive number. -/
theorem exists_bootstrapConstants (P : Choices p) {K₀ εA CA a : ℝ} (hd : d₀ ∈ Ioc (0:ℝ) 1)
    (hK₀ : 1 ≤ K₀) (hA : AngularWitness P.toPreparation εA CA) (ha : 0 < a) :
    ∃ k : BootstrapConstants d₀, k.threshold ≤ a ∧ k.Improves P := by
  obtain ⟨a₃,C,ha₃,-,hC,H₃⟩ := prefix_cap_bounds P P.seed.heat
  obtain ⟨aF,h₀,As,D₀,Cl,Co,Ko,hK,haF,hh₀,-,hD₀,hCl,hCo,-,HF⟩ :=
    angular_ordinary P hA hd.1.le hK₀ hC
  obtain ⟨Kf,hKf,HK⟩ := exists_parallelFrame (C := C) hD₀ hCo hCl
  have hΛ : 1 ≤ prefixConstant d₀ := one_le_prefixConstant hd.1.le
  have hcost := sharpCost_bounds hΛ hD₀ hKf hC hCo hCl
  obtain ⟨h₁,a₁,B,HS⟩ := Bootstrap.SharpEstimate.prepared P.seed hcost.1
  let Ks := sharpCost (prefixConstant d₀) D₀ Kf C Co Cl
  let Cs := max Ks B
  have hKs : 1 ≤ Ks := hcost.1
  have hCs : 1 ≤ Cs := hKs.trans (le_max_left _ _)
  let Cbr := max (6*C) (max (max 1 CA) (Co + 2*C + 3*Cs))
  have hsum : Co + 2*C + 3*Cs ≤ Cbr := (le_max_right _ _).trans (le_max_right _ _)
  let k : BootstrapConstants d₀ :=
    { chart := D₀, initial := C, ordinary := Co, lapse := Cl, frame := Kf, sharp := Cs
      broad := Cbr, size := min h₀ h₁, threshold := min (min a 1) (min (min aF a₃) a₁)
      one_frame := hKf, frame_le := hcost.2.2.1, cost_le := le_max_left _ _
      sharp_le := le_trans (by linarith) hsum
      size_mem := ⟨lt_min hh₀.1 HS.ray.1,(min_le_left _ _).trans hh₀.2⟩
      threshold_mem := ⟨lt_min (lt_min ha one_pos) (lt_min (lt_min haF ha₃) HS.data.1),
        (min_le_left _ _).trans (min_le_right _ _)⟩ }
  refine ⟨k,(min_le_left _ _).trans (min_le_left _ _),?_,?_⟩
  · intro D hs S d z I N R hη
    have hε : D.d.η.toReal ≤ z.η := I.input
    have hz : z.η ≤ a₃ :=
      ((hη.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
    have hcap := H₃ D hs I N.comparison R.toPrefixLabels (hε.trans hz)
    obtain ⟨D₁,hD₁⟩ := R.comparison
    refine ⟨hcap,(hcap.initial_row hD₁).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [← mul_assoc]
    exact mul_le_mul (le_max_left _ _) hε hcap.nonneg (zero_le_one.trans k.one_broad)
  · intro D hs S d z I N R h hh hsize hη hbr hrow
    have hη₀ : 0 < z.η := z.η_mem.1
    have hε : D.d.η.toReal ≤ z.η := I.input
    have hz₁ : z.η ≤ min (min aF a₃) a₁ := hη.trans (min_le_right _ _)
    have hz₂ : z.η ≤ min aF a₃ := hz₁.trans (min_le_left _ _)
    have hcap := H₃ D hs I N.comparison R.toPrefixLabels (hε.trans (hz₂.trans (min_le_right _ _)))
    have hr₁ : I.runningRow 0 S ≤ ENNReal.ofReal h := le_self_add.trans hrow
    have hr₂ : I.runningRow 1 S ≤ ENNReal.ofReal h := le_add_self.trans hrow
    have hbroad : I.Broad K₀ h := (I.broad_iff R).mpr ⟨hK₀,hh.le,hr₁,
      hr₂.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))),
      (runningRow_third_le _ _).trans hr₂⟩
    have hh₁ : h ≤ h₀ := hsize.trans (min_le_left _ _)
    have hr₀ : max h (max 1 CA * D.d.η.toReal) ≤ h := by
      refine max_le le_rfl ?_
      have h₂ : max 1 CA ≤ Cbr := (le_max_left _ _).trans (le_max_right _ _)
      have h₃ : max 1 CA * D.d.η.toReal ≤ Cbr * z.η :=
        mul_le_mul h₂ hε hcap.nonneg (zero_le_one.trans k.one_broad)
      have h₄ : 4 * Cbr * z.η ≤ h := hbr
      have h₅ : 0 ≤ Cbr * z.η := mul_nonneg (zero_le_one.trans k.one_broad) hη₀.le
      linarith
    have hh₂ : h ≤ 1/1000 := hh₁.trans hh₀.2
    obtain ⟨⟨-,hang,-,-⟩,-,-,H,hl,ho⟩ :=
      HF D hs I N R hcap hbroad (hz₂.trans (min_le_left _ _)) hh₁ hr₀ hh₂
    obtain ⟨_,_,_,hlap,_⟩ := hl
    obtain ⟨_,_,_,hord,_⟩ := ho
    have hb (σ : Sign) (θ : Sphere) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Space) :
        I.transported.b σ (t,x) θ ≤ 2 := by
      have h₂ := (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)).trans
        ((le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _)).trans
          (hang.pointwise σ (t,x) ht θ))
      have h₃ := (abs_le.mp h₂).2
      linarith
    exact prefix_improvement (k := k) (N := N) (R := R) hh hsize hbr hsum hcap H hlap hord hb
      (fun J σ θ v => HK J σ θ v) HS (hsize.trans (min_le_right _ _))
      (hz₁.trans (min_le_right _ _)) (le_max_right _ _) hr₁

end Curvature.Strategy.Provisional
