import Curvature.Strategy.FaceRecords.Comparison
import Curvature.Strategy.Provisional.AngularCharts.Ordinary
import Curvature.Strategy.Provisional.CapTraces

/-!
# Construction of the records on an improved prefix

Lemma `st:fd152-4:face-inputs`. The common choices, the distortion bound `d₀`, the constant `C_br`
of the broad rows, the heat profiles and the witnesses of the angular cap bounds are fixed first.
They determine the constants of the face records and a threshold for `η`. On every prefix with the
normal record at `d₀` and with broad rows at most `C_br η` the prescribed qualitative labels carry
the face records, both charts have comparison two, and all conclusions of the angular chart lemma
hold at `h = C_br η` and `r = max(C_br,C_cap) η`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant one_le_prefixConstant)
open Optical
open Optical.NormalData (Event Sign plus)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The three broad rows with the common right side `B`. -/
structure BroadRows {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} (I : Inputs P D hs S d z) (B : ℝ) : Prop where
  rays : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), rayRow I.transported σ θ v S ≤ ENNReal.ofReal B
  energies : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), energyRow I.transported σ θ v S ≤ ENNReal.ofReal B
  shear : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), shearRow I.transported σ θ v S ≤ ENNReal.ofReal B

/-- **Lemma** `st:fd152-4:face-inputs`. Fix the common choices, witnesses `ε_A,C_A'` of the angular
cap bounds, `d₀ ≥ 0`, `K₀,C_br ≥ 1` and the heat profiles. There are `a > 0` and constants k of
the face records with `C_cap = max(1,C_A')` and `C_b = 128 max(C_br,C_cap)`, chosen before the
datum, such that for all prefix inputs with the normal record at `d₀`, qualitative records R on it,
`η ≤ a` and broad rows at most `C_br η`, the labels R carry the face records. Both charts and their
section metrics have comparison two. At `h = C_br η` and `r = max(C_br,C_cap) η` one has
`128r ≤ 1/800`, all conclusions of the quantitative ray theorem on `[0,S]`, the comparison of the
mixed norms of the two charts with the factor D, the lapse estimates with `C_ℓ m` and the ordinary
estimates with `C_o η` in both charts. -/
theorem face_inputs (P : Choices p) {εA CA d₀ K₀ Cbr : ℝ} (q : Heat.Profiles)
    (hA : AngularWitness P.toPreparation εA CA) (hd : 0 ≤ d₀) (hK₀ : 1 ≤ K₀) (hbr : 1 ≤ Cbr) :
    ∃ (a : ℝ) (k : RecordConstants) (hK : k.chart ≤ k.face), 0 < a ∧ k.distortion = d₀ ∧
      k.broad = Cbr ∧ k.cap = max 1 CA ∧ k.label = 128 * max Cbr (max 1 CA) ∧ k.profiles = q ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S d : ℝ} {z : Sizes}
        (I : Inputs P D hs S d z) (N : NormalRecord I k.distortion)
        (R : I.Qualitative N.comparison),
        z.η ≤ a → BroadRows I (Cbr * z.η) →
          ∃ F : FaceRecords k I, F.labels = R ∧
            128 * (max Cbr (max 1 CA) * z.η) ≤ 1/800 ∧
            AngularEstimates (I.uniformDatum N.comparison) I.plusSeed (max Cbr (max 1 CA) * z.η) ∧
            ChartEstimates I N.comparison R.toPrefixLabels k.chart (max Cbr (max 1 CA) * z.η) ∧
            (∃ H : R.toPrefixLabels.Comparison k.chart, LapseEstimates I N H k.lapse ∧
              OrdinaryEstimates I N.comparison H hK (Cbr * z.η) k.ordinary) ∧
            ∀ (σ : Sign) (θ : Sphere), (R.graphChart σ θ).Comparison 2 ∧
              (R.angularChart σ θ).Comparison 2 ∧
              ∀ t ∈ Icc 0 S, ∀ (c : ℝ) (y e : EuclideanSpace ℝ (Fin 2)),
                ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (R.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
                  (R.graphChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) ∧
                ((2:ℝ)⁻¹ * ‖e‖^2 ≤ (R.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ∧
                  (R.angularChart σ θ).metric (t,(c,y)) (0,e) (0,e) ≤ 2 * ‖e‖^2) := by
  obtain ⟨a₃,C,ha₃,-,hC,H₃⟩ := prefix_cap_bounds P q
  obtain ⟨aF,h₀,As,D₀,Cl,Co,Ko,hK,haF,hh₀,hAs,hD₀,hCl,hCo,hKo,HF⟩ :=
    angular_ordinary P hA hd hK₀ hC
  have hcap : (1:ℝ) ≤ max 1 CA := le_max_left _ _
  have hH : 1 ≤ max Cbr (max 1 CA) := hbr.trans (le_max_left _ _)
  let k : RecordConstants :=
    { distortion := d₀, broad := Cbr, chart := D₀, seed := As, cap := max 1 CA
      label := 128 * max Cbr (max 1 CA), initial := C, lapse := Cl, ordinary := Co, face := Ko
      profiles := q, distortion_nonneg := hd, one_broad := hbr, one_chart := hD₀, one_seed := hAs
      one_cap := hcap, one_label := by linarith, one_initial := hC, one_lapse := hCl
      one_ordinary := hCo, one_face := hKo }
  obtain ⟨ag,hag,Hg⟩ := label_comparison P k
  refine ⟨min (min a₃ aF) (min (h₀/Cbr) (min (1/(800*128*max Cbr (max 1 CA))) ag)),k,hK,
    lt_min (lt_min ha₃ haF) (lt_min (div_pos hh₀.1 (by linarith)) (lt_min (by positivity) hag)),
    rfl,rfl,rfl,rfl,rfl,?_⟩
  intro D hs S d z I N R hz hB
  have hη : 0 < z.η := z.m_mem.1.trans_le z.m_le
  have hz₁ := (hz.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hz₂ := (hz.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hz₃ := (hz.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hz₄ := ((hz.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hz₅ := ((hz.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hin : D.d.η.toReal ≤ z.η := I.input
  have hin₀ : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have hr : 128 * (max Cbr (max 1 CA) * z.η) ≤ 1/800 := by
    have h := mul_le_mul_of_nonneg_left hz₄ (show 0 ≤ 128 * max Cbr (max 1 CA) by positivity)
    rw [← mul_assoc]
    refine h.trans_eq ?_
    field_simp
  have hbroad : I.Broad K₀ (Cbr * z.η) :=
    ⟨hK₀,by positivity,hB.rays,fun σ θ v => (hB.energies σ θ v).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))),hB.shear⟩
  have hc : CapBounds R.toLabelCharts q D.d.η.toReal C := H₃ D hs I N.comparison R.toPrefixLabels
    (hin.trans hz₁)
  have hr₀ : max (Cbr * z.η) (max 1 CA * D.d.η.toReal) ≤ max Cbr (max 1 CA) * z.η :=
    max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le)
      (mul_le_mul (le_max_right _ _) hin hin₀ (by positivity))
  have hh : Cbr * z.η ≤ h₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith)).mp hz₃
  obtain ⟨⟨hrec,hang,-,hlog⟩,hchart,-,H,hl,ho⟩ :=
    HF D hs I N R hc hbroad hz₂ hh hr₀ (by linarith)
  obtain ⟨hunit,_,_,hlap,_⟩ := id hl
  obtain ⟨_,_,ht,hord,hface⟩ := id ho
  have hlab : k.label * z.η = 128 * (max Cbr (max 1 CA) * z.η) := mul_assoc _ _ _
  let F : FaceRecords k I :=
    { normal := N, labels := R, comparison := H, rays := hB.rays, energies := hB.energies
      shear := hB.shear, angular := hrec
      metric := fun σ θ t ht q v w => (hchart.near σ θ t ht q v w).trans_eq (by rw [hlab])
      frame := fun σ y hy θ => (hang.pointwise σ y hy θ).trans_eq hlab.symm
      plus_cap := fun x θ => hlog θ x
      caps := hc, unit := hunit.2, lapse := hlap, threshold := ht
      face_comparison := fun σ θ => (H.angular σ θ).mono (by linarith) hK
      faces := fun σ θ v => (hface σ θ v).1.1
      ordinary := hord }
  exact ⟨F,rfl,hr,hang,hchart,⟨H,hl,ho⟩,fun σ θ => Hg F hz₅ σ θ⟩

end Curvature.Strategy.Provisional
