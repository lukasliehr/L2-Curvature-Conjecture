import Curvature.Strategy.Provisional.AngularCharts
import Curvature.Strategy.Provisional.GraphLabels
import Curvature.Strategy.Provisional.Ordinary.Energies
import Curvature.Strategy.Provisional.Ordinary.Lapse
import Curvature.Strategy.Provisional.Ordinary.Qualitative
import Curvature.Strategy.Provisional.Transition

/-!
# Angular charts and ordinary estimates at a broad bound

Lemma `st:fd152-4:angular-charts`. The first broad row bounds the sum of the four ray norms by `h`,
so the angular charts of the capped prefix are available at every `r ≥ max(h,C_cap ε_in)`. The graph
lemma compares the charts for the prescribed bases. The labels at given bases are unique on `[0,S]`,
so the comparison holds on the prescribed labels, and the lapse and energy estimates apply to them.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (one_le_prefixConstant prefixConstant)
open Optical
open Optical.Lapse (provisionalThreshold)
open Optical.NormalData (Event Sign plus)
open Optical.NormalizedPhase (join)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Labels with the same bases -/

section Bases
variable {S Λ : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {L L' : LabelCharts h}

private theorem diffeo_ext {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E ≃ₘ[ℝ] F} (h : ∀ y, f.symm y = g.symm y) :
    f = g := by
  refine Diffeomorph.ext fun x => ?_
  rw [← g.apply_symm_apply (f x),← h,f.symm_apply_apply]

/-- The graph charts on `[0,S]` are determined by the plane bases. -/
theorem LabelCharts.graph_unique (hp : L.plane = L'.plane) (σ : Sign) (θ : Sphere) {t : ℝ}
    (ht : t ∈ Icc 0 S) : L.graph σ θ t = L'.graph σ θ t :=
  diffeo_ext fun x => by rw [L.graph_symm σ θ t ht,L'.graph_symm σ θ t ht,hp]

/-- The angular charts on `[0,S]` are determined by the round bases. -/
theorem LabelCharts.angular_unique (hr : L.round = L'.round) (σ : Sign) (θ : Sphere) {t : ℝ}
    (ht : t ∈ Icc 0 S) : L.angular σ θ t = L'.angular σ θ t :=
  diffeo_ext fun x => by rw [L.angular_symm σ θ t ht,L'.angular_symm σ θ t ht,hr]

/-- The comparison bounds depend only on the bases. -/
theorem LabelCharts.Bounded.of_bases {D : ℝ} (H : L.Bounded D) (hp : L.plane = L'.plane)
    (hr : L.round = L'.round) : L'.Bounded D := by
  have hT (σ θ) {t : ℝ} (ht : t ∈ Icc 0 S) : L.transition σ θ t = L'.transition σ θ t := by
    rw [LabelCharts.transition,LabelCharts.transition,graph_unique hp σ θ ht,
      angular_unique hr σ θ ht]
  refine ⟨H.one,fun σ θ => FaceChart.comparison_congr (fun t ht x => ?_) (H.graph σ θ),
    fun σ θ => FaceChart.comparison_congr (fun t ht x => ?_) (H.angular σ θ),
    fun σ θ t ht => ?_,fun σ θ t ht => ?_⟩
  · rw [L.graphChart_inverse,L'.graphChart_inverse,graph_unique hp σ θ ht]
  · rw [L.angularChart_inverse,L'.angularChart_inverse,angular_unique hr σ θ ht]
  · rw [← hT σ θ ht]
    exact H.transition σ θ t ht
  · rw [← hT σ θ ht]
    exact H.transition_symm σ θ t ht

end Bases

/-! ### The conclusions on the prescribed labels -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Conclusions
variable {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} (I : Inputs P D hs S d z)

/-- The conclusions of the graph lemma on labels L with the comparison `D₀`, and the angular error
`‖g_a - I₃‖ ≤ 128r` in the round labels. The transition is independent of time, the mixed norms of
the two charts are comparable and the ray suprema agree. -/
structure ChartEstimates {Λ : ℝ} (hc : Compared I.toFramed Λ) (L : I.Labels hc) (D₀ r : ℝ) :
    Prop where
  comparison : L.Comparison D₀
  near : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ q v w : FaceLabels,
    |(L.angularChart σ θ).metric (t,q) v w - (v.1*w.1 + ⟪v.2,w.2⟫)| ≤
      128 * r * (‖join v‖ * ‖join w‖)
  transition : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 S, ∀ y : R₂,
    L.transition σ θ t (v,y) = (v,L.planar σ θ v y)
  maxima : ∀ (σ : Sign) (θ : Sphere) (v : ℝ) (m : Event → ℝ),
    ContinuousOn m (faceSet I.transported σ θ v S) →
      ENNReal.ofReal D₀⁻¹ * L.graphMax σ θ v m ≤ L.angularMax σ θ v m ∧
        L.angularMax σ θ v m ≤ ENNReal.ofReal D₀ * L.graphMax σ θ v m
  suprema : ∀ (σ : Sign) (θ : Sphere) (v : ℝ), ∀ s ≤ S, ∀ (q : ℝ≥0∞) (m : Event → ℝ),
    ⨆ y : R₂, eLpNorm (fun t => m ((L.graphChart σ θ).face v (t,y))) q
        (volume.restrict (Icc 0 s)) =
      ⨆ y : R₂, eLpNorm (fun t => m ((L.angularChart σ θ).face v (t,y))) q
        (volume.restrict (Icc 0 s))

/-- The conclusions of `st:fd152-2:lapse` on labels L of comparison `D₀`, with lapse data of size
`32m` and the constant C. -/
def LapseEstimates {e : ℝ} (N : NormalRecord I e) {L : I.Labels N.comparison} {D₀ : ℝ}
    (H : L.Comparison D₀) (C : ℝ) : Prop :=
  ∃ (ha : 32 * z.m ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ 32 * z.m)
    (ht : 32 * z.m < provisionalThreshold (prefixConstant e)),
    I.LapseBounded C ∧
    (I.lapseData N.comparison ha hm).ambientSize ≤ ENNReal.ofReal (C * z.m) ∧
    ∀ (σ : Sign) (θ : Sphere) (v s₀ s₁ : ℝ) (h₀ : 0 ≤ s₀) (h : s₀ ≤ s₁) (h₁ : s₁ ≤ S),
      SectionLapse I.transported σ θ v
          (I.graphFamily N.comparison ha hm ht.le H σ θ h₀ h h₁) (ENNReal.ofReal (C * z.m)) ∧
        SectionLapse I.transported σ θ v
          (I.angularFamily N.comparison ha hm ht.le H σ θ h₀ h h₁) (ENNReal.ofReal (C * z.m))

/-- The conclusions of `st:fd152-2:ordinary` on labels L of comparison `D₀ ≤ K`. Both charts of
every face carry the ordinary face data with the parameters `(K,Λ,h,max(32m,η))`, all estimates of
the ordinary face theorem hold at `Cη`, and the labels have the ordinary bounds with C. -/
def OrdinaryEstimates {Λ : ℝ} (hc : Compared I.toFramed Λ) {L : I.Labels hc} {D₀ K : ℝ}
    (H : L.Comparison D₀) (hK : D₀ ≤ K) (h C : ℝ) : Prop :=
  ∃ (ha : max (32 * z.m) z.η ∈ Icc (0:ℝ) 1)
    (hm : (1 + 2 * √2) * z.m ≤ max (32 * z.m) z.η)
    (ht : max (32 * z.m) z.η ≤ provisionalThreshold Λ),
    I.Ordinary L C ∧ ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
      (FixedFace.OrdinaryFace (I.angularCharts hc ha hm ht H hK σ θ) v S h ∧
        FaceEstimates (I.angularCharts hc ha hm ht H hK σ θ) v I.full_interval
          (ENNReal.ofReal (C * z.η))) ∧
      (FixedFace.OrdinaryFace (I.graphCharts hc ha hm ht H hK σ θ) v S h ∧
        FaceEstimates (I.graphCharts hc ha hm ht H hK σ θ) v I.full_interval
          (ENNReal.ofReal (C * z.η)))

end Conclusions

/-- **Lemma** `st:fd152-4:angular-charts`. Fix the common choices, witnesses `ε_A,C_A'` of the cap
bounds, `d₀ ≥ 0`, `K₀ ≥ 1` and a cap constant `C ≥ 1`. There are `a_f > 0`, `h_o ∈ (0,1/1000]` and
`A_seed,D₀,C_ℓ,C_o,K_o ≥ 1`, depending on these choices alone, with the following property. Take
prefix inputs with the normal record at `d₀`, qualitative records with the cap bounds
`(ε_in,C)`, and the three broad bounds at `(K₀,h)`. If `η ≤ a_f`, `0 ≤ h ≤ h_o` and
`max(h,C_cap ε_in) ≤ r ≤ 1/1000`, then all conclusions of `angular_charts` hold at r. On the
prescribed labels the conclusions of the graph lemma hold with `D₀`, those of the lapse lemma with
`C_ℓ` and those of the ordinary lemma with `(K_o,C_o)` at the original h. -/
theorem angular_ordinary (P : Choices p) {εA CA d₀ K₀ C : ℝ}
    (hA : AngularWitness P.toPreparation εA CA) (hd : 0 ≤ d₀) (hK₀ : 1 ≤ K₀) (hC : 1 ≤ C) :
    ∃ (aF h₀ Aseed D₀ Cl Co Ko : ℝ) (hK : D₀ ≤ Ko), 0 < aF ∧ h₀ ∈ Ioc (0:ℝ) (1/1000) ∧
      1 ≤ Aseed ∧ 1 ≤ D₀ ∧ 1 ≤ Cl ∧ 1 ≤ Co ∧ 1 ≤ Ko ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S d : ℝ} {z : Sizes}
        (I : Inputs P D hs S d z) (N : NormalRecord I d₀) (R : I.Qualitative N.comparison)
        {q : Heat.Profiles}, CapBounds R.toLabelCharts q D.d.η.toReal C →
        ∀ {h r : ℝ}, I.Broad K₀ h → z.η ≤ aF → h ≤ h₀ → max h (max 1 CA * D.d.η.toReal) ≤ r →
          r ≤ 1/1000 →
            (AngularRecord I Aseed ∧
              AngularEstimates (I.uniformDatum N.comparison) I.plusSeed r ∧
              AngularCap D.h (capPhase (P.U D hs) plus) (max 1 CA * D.d.η.toReal) ∧
              ∀ (θ : Sphere) (x : Space), |Real.log (I.transported.b plus (0,x) θ)| +
                ‖angularD (fun ν => Real.log (I.transported.b plus (0,x) ν)) θ‖ +
                  ‖angularGram I.transported plus (0,x) θ - innerSL ℝ‖ ≤
                    max 1 CA * D.d.η.toReal) ∧
            ChartEstimates I N.comparison R.toPrefixLabels D₀ r ∧
            CapBounds R.toLabelCharts q D.d.η.toReal C ∧
            ∃ H : R.toPrefixLabels.Comparison D₀,
              LapseEstimates I N H Cl ∧ OrdinaryEstimates I N.comparison H hK h Co := by
  obtain ⟨a₁,Aseed,ha₁,hAs,H₁⟩ := angular_charts P hA
  obtain ⟨a₂,D₀,ha₂,hD₀,H₂⟩ := exists_label_charts P (prefixConstant d₀)
  obtain ⟨Cl,a₄,hCl,ha₄,H₄⟩ := lapse_bounds P d₀ D₀
  obtain ⟨Ko,Co,h₀,a₀,hK,hCo,hh₀,ha₀,H₀⟩ :=
    ordinary_energies (one_le_prefixConstant hd) hK₀ hD₀ hC
  refine ⟨min (min a₁ a₂) (min a₄ a₀),h₀,Aseed,D₀,Cl,Co,Ko,hK,
    lt_min (lt_min ha₁.1 ha₂.1) (lt_min ha₄ ha₀),hh₀,hAs,hD₀,hCl,hCo,hD₀.trans hK,?_⟩
  intro D hs S d z I N R q hcap h r hB hη hh hr₀ hr
  have hε : D.d.η.toReal ≤ min a₁ a₂ := I.input.trans (hη.trans (min_le_left _ _))
  have hη' : z.η ≤ min a₄ a₀ := hη.trans (min_le_right _ _)
  have hray (θ : Sphere) (v : ℝ) (γ : ℝ → Space) (hγ : IsRay I.transported plus θ v γ) :
      raySum I.transported plus θ S γ ≤ ENNReal.ofReal r :=
    (raySum_le hγ S).trans ((hB.rays plus θ v).trans
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hr₀)))
  have hang := H₁ D hs I N (hε.trans (min_le_left _ _)) hray ((le_max_right _ _).trans hr₀) hr
  obtain ⟨L,hp,hround,hL⟩ := H₂ D hs (hε.trans (min_le_right _ _)) I N.comparison hang.1
    R.plane R.round
  have H : R.toPrefixLabels.Comparison D₀ := (hL.of_bases hp hround).comparison
  refine ⟨hang,⟨H,fun σ θ t ht q v w => ?_,fun σ θ v t ht y => ?_,fun σ θ v m hm => ?_,
    fun σ θ v s hs q m => ?_⟩,hcap,H,H₄ I N R.toPrefixLabels H (hη'.trans (min_le_left _ _)),
    H₀ I N.comparison R.toPrefixLabels H hcap hB hh (hη'.trans (min_le_right _ _))⟩
  · exact (I.uniformDatum N.comparison).label_near (hang.2.1.full.charts σ)
      (fun t ht x => R.toLabelCharts.angular_symm σ θ t ht x) ht q v w
  · exact R.toLabelCharts.transition_planar σ θ v ht y
  · exact R.toPrefixLabels.max_comparison H σ θ v hm
  · exact R.toLabelCharts.ray_supremum σ θ v hs q m

end Curvature.Strategy.Provisional
