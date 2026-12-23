import Curvature.Optical.FixedFace.Cap.Energy
import Curvature.Optical.FixedFace.Ordinary.Energy
import Curvature.Strategy.Provisional.Ordinary.FaceData

/-!
# Ordinary energies on a broad face

Label `st:fd152-2:ordinary`. For labels of comparison D, cap bounds with `(ε_in,C)` and the three
broad rows with K₀ and a small h, every full face carries ordinary face data of size `max(32m,η)`,
in the angular and in the graph coordinates. The fixed-k estimate with its transverse estimate and
the ordinary estimate hold in both charts with bounds of size η, for `n dt dA_t` and for `dt dA_t`.
They give the ordinary bounds of `st:fd152-2:ordinary-bounds`. All constants are chosen before the
prefix choices and the slab.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

attribute [local instance] Curvature.Time.Domain.charts Curvature.Time.Domain.manifold

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (provisionalThreshold provisionalThreshold_mem)
open Optical.NormalData (Event Sign)
open Sobolev (classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The conclusions of `st:first-optical:fixed-k:energy`, including the transverse estimate for k,
and of `st:first-optical:fixed-ordinary:energy` on the face of level v over `[0,s]`, all with the
bound r. The measure m is `n dt dA_t` or `dt dA_t`. -/
structure FaceEstimates {S Λ a K : ℝ} {B : Lapse.Data S Λ a} (C : FixedFace.Charts B K) (v : ℝ)
    {s : ℝ} (hs : s ∈ Ioc 0 S) (r : ℝ≥0∞) : Prop where
  initial : C.initialHalf v hs ≤ r
  second : ∀ m, m = (C.plane v hs).ν ∨ m = (C.plane v hs).μ →
    eLpNorm (fun z => √(∑ i, (C.cylinder v hs).lengthSq z
        ((C.cylinder v hs).K z ((C.cylinder v hs).frame z i)))) 2 m +
      eLpNorm (fun z => √((C.cylinder v hs).square ((C.cylinder v hs).D (C.cylinder v hs).K) z)) 2
        m + C.secondHalf v hs + ∑ i, (C.plane v hs).energy m (C.energyField v i) ≤ r
  transverse : ∀ m, m = (C.plane v hs).ν ∨ m = (C.plane v hs).μ →
    eLpNorm ((C.plane v hs).length (C.faceField v C.incomingKappa)) 2 m +
      eLpNorm (fun z => C.incomingDelta (C.faceIn v z)) 2 m ≤ r
  ordinary : ∀ {s' : ℝ} (hs' : s' ∈ Ioc 0 s),
    let H := C.plane v (FixedFace.prefix_time hs hs')
    C.ordinaryEnergy v (FixedFace.prefix_time hs hs') H.ν ≤ r ∧
      C.ordinaryEnergy v (FixedFace.prefix_time hs hs') H.μ ≤ r

/-- The estimates hold with a constant depending on K and Λ for ordinary face data with small h. -/
theorem face_estimates (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ c C₁ : ℝ, 0 < c ∧ 0 < C₁ ∧
    ∀ {S a : ℝ} {B : Lapse.Data S Λ a} {C : FixedFace.Charts B K} {v s h : ℝ}
      (F : FixedFace.OrdinaryFace C v s h), h ≤ c →
        FaceEstimates C v F.time (ENNReal.ofReal (C₁*a)) := by
  obtain ⟨c₁,hc₁,h₁⟩ := FixedFace.second_energy K Λ hK hΛ
  obtain ⟨c,A₂,hc,hA₂,h₂⟩ := FixedFace.ordinary_energy K Λ hK hΛ
  refine ⟨c,max c₁ A₂,hc,lt_max_of_lt_left hc₁,fun {S a B C v s h} F hh => ?_⟩
  have ha : 0 ≤ a := B.range.1
  have k₁ : ENNReal.ofReal (c₁*a) ≤ ENNReal.ofReal (max c₁ A₂ * a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)
  have k₂ : ENNReal.ofReal (A₂*a) ≤ ENNReal.ofReal (max c₁ A₂ * a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
  obtain ⟨e₁,e₂⟩ := h₁ S a B C v s h F.toFace F.curvature
  have hζ : (C.plane v F.time).E (C.torsion v) ≤ ENNReal.ofReal (h + K*a) :=
    (((le_add_self.trans le_self_add).trans le_self_add).trans F.energies)
  exact ⟨e₁.trans k₁,fun m hm => (e₂ m hm).1.trans k₁,fun m hm => ((e₂ m hm).2 hζ).trans k₁,
    fun hs' => ⟨(h₂ F hh hs').1.trans k₂,(h₂ F hh hs').2.trans k₂⟩⟩

/-- The first derivative of the initial section metric in `L²(dy)`. -/
theorem initialGradient_norm {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hA : ∀ {K : ℝ} (P : Heat.Plane.Comparable K) (y : R₂),
      ‖fderiv ℝ P.g y‖ ≤ A₀ * ‖classicalGradient P.matrix y‖)
    {S Λ a K s b : ℝ} {B : Lapse.Data S Λ a} (F : FixedFace.Charts B K) (v : ℝ)
    (hs : s ∈ Ioc 0 S)
    (hb : eLpNorm (classicalGradient ((F.plane v hs).P 0).matrix) 2 volume ≤ ENNReal.ofReal b) :
    eLpNorm (F.initialGradient v) 2 volume ≤ ENNReal.ofReal (3*A₀*b) := by
  have hc : 0 ≤ 3*A₀ := by linarith
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (f := F.initialGradient v)
    (g := classicalGradient ((F.plane v hs).P 0).matrix) (c := 3*A₀) (ae_of_all _ fun y => by
      have h₀ : ‖F.initialGradient v y‖ = F.initialGradient v y :=
        Real.norm_of_nonneg (Real.sqrt_nonneg _)
      rw [h₀]
      refine (initialGradient_le F v hs y).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA _ y) (by norm_num)) 2
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hb _

variable {S d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

section Charts
variable (I : Inputs P D hs S d z) {Λ : ℝ} (hc : Compared I.toFramed Λ) {a : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ a) (ht : a ≤ provisionalThreshold Λ)
    {L : I.Labels hc} {D₀ K : ℝ} (H : L.Comparison D₀) (hK : D₀ ≤ K) (σ : Sign) (θ : Sphere)

/-- The fixed-face charts of the angular labels. -/
def Inputs.angularCharts : FixedFace.Charts (I.lapseData hc ha hm) K :=
  I.fixedCharts hc ha hm ht (L.angularChart σ θ) (L.angular σ θ) (fun _ => rfl) (H.angular σ θ)
    H.one hK

/-- The fixed-face charts of the graph labels. -/
def Inputs.graphCharts : FixedFace.Charts (I.lapseData hc ha hm) K :=
  I.fixedCharts hc ha hm ht (L.graphChart σ θ) (L.graph σ θ) (fun _ => rfl) (H.graph σ θ) H.one hK

theorem Inputs.angular_link (v : ℝ) : I.FaceLink hc ha hm (L.angularChart σ θ)
    (I.angularCharts hc ha hm ht H hK σ θ) v :=
  I.fixedCharts_link hc ha hm ht (L.angularChart σ θ) (L.angular σ θ) (fun _ => rfl)
    (H.angular σ θ) H.one hK v

theorem Inputs.graph_link (v : ℝ) : I.FaceLink hc ha hm (L.graphChart σ θ)
    (I.graphCharts hc ha hm ht H hK σ θ) v :=
  I.fixedCharts_link hc ha hm ht (L.graphChart σ θ) (L.graph σ θ) (fun _ => rfl)
    (H.graph σ θ) H.one hK v

theorem Inputs.angular_matrix (v : ℝ) (y : R₂) :
    (((I.angularCharts hc ha hm ht H hK σ θ).plane v I.full_interval).P 0).matrix y =
      (L.angularChart σ θ).sectionMatrix (0,(v,y)) :=
  I.fixedCharts_matrix hc ha hm ht (L.angularChart σ θ) (L.angular σ θ) (fun _ => rfl)
    (H.angular σ θ) H.one hK v I.full_interval (left_mem_Icc.mpr I.full_interval.1.le) y

theorem Inputs.graph_matrix (v : ℝ) (y : R₂) :
    (((I.graphCharts hc ha hm ht H hK σ θ).plane v I.full_interval).P 0).matrix y =
      (L.graphChart σ θ).sectionMatrix (0,(v,y)) :=
  I.fixedCharts_matrix hc ha hm ht (L.graphChart σ θ) (L.graph σ θ) (fun _ => rfl)
    (H.graph σ θ) H.one hK v I.full_interval (left_mem_Icc.mpr I.full_interval.1.le) y

end Charts

/-- **Lemma** `st:fd152-2:ordinary`. The constants K, C₀, h₀ and a₀ depend on Λ, K₀, D₀ and C
only. In particular they are chosen before the prefix choices, the profiles of the cap bounds and
the inputs. On every full face the angular and the graph charts carry ordinary face data of size
`max(32m,η)`, all conclusions of the fixed-k and of the ordinary proposition hold in both charts
with the bound `C₀η`, and the labels satisfy the ordinary bounds with C₀. -/
theorem ordinary_energies {Λ K₀ D₀ C : ℝ} (hΛ : 1 ≤ Λ) (_hK₀ : 1 ≤ K₀) (hD₀ : 1 ≤ D₀)
    (hC : 1 ≤ C) : ∃ (K C₀ h₀ a₀ : ℝ) (hK : D₀ ≤ K), 1 ≤ C₀ ∧ h₀ ∈ Ioc (0:ℝ) (1/1000) ∧ 0 < a₀ ∧
    ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
      {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ} {z : Sizes}
      (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) (L : I.Labels hc)
      (H : L.Comparison D₀) {q : Heat.Profiles}, CapBounds L.toLabelCharts q D.d.η.toReal C →
      ∀ {h : ℝ}, BroadBounds I.transported K₀ h z.η → h ≤ h₀ → z.η ≤ a₀ →
        ∃ (ha : max (32 * z.m) z.η ∈ Icc (0:ℝ) 1)
          (hm : (1 + 2 * √2) * z.m ≤ max (32 * z.m) z.η)
          (ht : max (32 * z.m) z.η ≤ provisionalThreshold Λ),
          I.Ordinary L C₀ ∧ ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
            (FixedFace.OrdinaryFace (I.angularCharts hc ha hm ht H hK σ θ) v S h ∧
              FaceEstimates (I.angularCharts hc ha hm ht H hK σ θ) v I.full_interval
                (ENNReal.ofReal (C₀ * z.η))) ∧
            (FixedFace.OrdinaryFace (I.graphCharts hc ha hm ht H hK σ θ) v S h ∧
              FaceEstimates (I.graphCharts hc ha hm ht H hK σ θ) v I.full_interval
                (ENNReal.ofReal (C₀ * z.η))) := by
  obtain ⟨C₁,hC₁,hE⟩ := cap_energy hD₀ hC
  obtain ⟨C₂,hC₂,hM⟩ := cap_metric hD₀ hC
  obtain ⟨A₀,hA₀,hA⟩ := metric_gradient
  set K := max D₀ (max K₀ (max C₁ (3*A₀*(C₂+C)))) with hKd
  have hDK : D₀ ≤ K := le_max_left _ _
  have hK₀K : K₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁K : C₁ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMK : 3*A₀*(C₂+C) ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK1 : 1 ≤ K := hD₀.trans hDK
  obtain ⟨c₀,C₃,hc₀,hC₃,hF⟩ := face_estimates K Λ hK1 hΛ
  have hτ := provisionalThreshold_mem hΛ
  refine ⟨K,1 + 32*(4*C₃),min (1/1000) c₀,provisionalThreshold Λ/32,hDK,by linarith,
    ⟨lt_min (by norm_num) hc₀,min_le_left _ _⟩,div_pos hτ.1 (by norm_num),?_⟩
  intro c A p P D hs S d z I hc L H q B h W hh hη
  have hm₀ := z.m_mem.1.le
  have hη₀ := z.η_mem.1.le
  have hmη := z.m_le
  have ha32 : max (32 * z.m) z.η ≤ 32 * z.η := max_le (by linarith) (by linarith)
  have ht : max (32 * z.m) z.η ≤ provisionalThreshold Λ := by linarith
  have ha : max (32 * z.m) z.η ∈ Icc (0:ℝ) 1 := ⟨hη₀.trans (le_max_right _ _),ht.trans hτ.2⟩
  have hm : (1 + 2 * √2) * z.m ≤ max (32 * z.m) z.η :=
    (mul_le_mul_of_nonneg_right array_factor hm₀).trans (le_max_left _ _)
  have hm₁₆ : 16 * z.m ≤ max (32 * z.m) z.η :=
    (mul_le_mul_of_nonneg_right (by norm_num) hm₀).trans (le_max_left _ _)
  have hεη : D.d.η.toReal ≤ max (32 * z.m) z.η := I.input.trans (le_max_right _ _)
  have hε₁ : D.d.η.toReal ≤ 1 := hεη.trans ha.2
  have hε₀ : 0 ≤ D.d.η.toReal := B.nonneg
  have hbig : C₃ * max (32 * z.m) z.η ≤ (1 + 32*(4*C₃)) * z.η := by
    nlinarith only [mul_le_mul_of_nonneg_left ha32 hC₃.le,mul_nonneg hC₃.le hη₀,hη₀]
  have hh₁ : h ≤ 1/1000 := hh.trans (min_le_left _ _)
  have hh₂ : h ≤ c₀ := hh.trans (min_le_right _ _)
  have hrows (σ : Sign) (θ : Sphere) (v : ℝ) : capRows I.transported σ θ v ≤
      ENNReal.ofReal (K * max (32 * z.m) z.η) := by
    rw [← (I.graph_link hc ha hm ht H hDK σ θ v).graph_energy]
    refine (hE L hε₁ H B σ θ v _ (I.graph_matrix hc ha hm ht H hDK σ θ v)).1.trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul hC₁K hεη hε₀ (zero_le_one.trans hK1)
  have hmetric {b : ℝ} (hb : b ≤ C₂ + C) : 3*A₀*(b * D.d.η.toReal) ≤ K := by
    have h₁ : b * D.d.η.toReal ≤ C₂ + C :=
      (mul_le_mul_of_nonneg_right hb hε₀).trans (mul_le_of_le_one_right (by linarith) hε₁)
    exact (mul_le_mul_of_nonneg_left h₁ (by linarith)).trans hMK
  have hang (σ : Sign) (θ : Sphere) (v : ℝ) :
      FixedFace.OrdinaryFace (I.angularCharts hc ha hm ht H hDK σ θ) v S h := by
    refine (I.angular_link hc ha hm ht H hDK σ θ v).ordinary W hh₁ hK₀K hm₁₆
      (le_max_right _ _) (hrows σ θ v) ?_
    refine (initialGradient_norm hA₀ (fun P y => (hA P y).1) _ v I.full_interval ?_).trans
      (ENNReal.ofReal_le_ofReal (hmetric (b := C₂) (by linarith)))
    rw [funext (I.angular_matrix hc ha hm ht H hDK σ θ v)]
    exact (le_add_left le_rfl).trans (hM L H B σ θ v)
  have hgra (σ : Sign) (θ : Sphere) (v : ℝ) :
      FixedFace.OrdinaryFace (I.graphCharts hc ha hm ht H hDK σ θ) v S h := by
    refine (I.graph_link hc ha hm ht H hDK σ θ v).ordinary W hh₁ hK₀K hm₁₆
      (le_max_right _ _) (hrows σ θ v) ?_
    refine (initialGradient_norm hA₀ (fun P y => (hA P y).1) _ v I.full_interval ?_).trans
      (ENNReal.ofReal_le_ofReal (hmetric (b := C) (by linarith)))
    have hr := (B.rows σ θ v _ (I.graph_matrix hc ha hm ht H hDK σ θ v)).graph
    rw [Bootstrap.Root.coordinate] at hr
    exact (((le_add_left le_rfl).trans le_self_add).trans le_self_add).trans hr
  have hmono {K' : ℝ} {F : FixedFace.Charts (I.lapseData hc ha hm) K'} {v : ℝ}
      (E : FaceEstimates F v I.full_interval (ENNReal.ofReal (C₃ * max (32 * z.m) z.η))) :
      FaceEstimates F v I.full_interval (ENNReal.ofReal ((1 + 32*(4*C₃)) * z.η)) := by
    have hr := ENNReal.ofReal_le_ofReal hbig
    exact ⟨E.initial.trans hr,fun m hm => (E.second m hm).trans hr,
      fun m hm => (E.transverse m hm).trans hr,
      fun hs' => ⟨(E.ordinary hs').1.trans hr,(E.ordinary hs').2.trans hr⟩⟩
  refine ⟨ha,hm,ht,⟨by linarith,fun σ θ v => ?_⟩,fun σ θ v =>
    ⟨⟨hang σ θ v,hmono (hF (hang σ θ v) hh₂)⟩,⟨hgra σ θ v,hmono (hF (hgra σ θ v) hh₂)⟩⟩⟩
  have E₁ := hF (hang σ θ v) hh₂
  have E₂ := hF (hgra σ θ v) hh₂
  have hfull : S ∈ Ioc 0 S := I.full_interval
  have e₁ := (I.angular_link hc ha hm ht H hDK σ θ v).maxima_le.trans (E₁.ordinary hfull).1
  have e₂ := (I.graph_link hc ha hm ht H hDK σ θ v).maxima_le.trans (E₂.ordinary hfull).1
  have e₃ := (le_add_left (le_refl _)).trans (E₁.second _ (.inl rfl))
  rw [(I.angular_link hc ha hm ht H hDK σ θ v).seven]
  set b := ENNReal.ofReal (C₃ * max (32 * z.m) z.η) with hb
  have hsum {x y g : ℝ≥0∞} {G A' : ℝ≥0∞} (h₁ : x + A' ≤ b) (h₂ : y + G ≤ b) (h₃ : g ≤ b) :
      x + g + (G + A') ≤ b + b + b := by
    calc x + g + (G + A') = (x + A') + G + g := by ring
      _ ≤ b + b + b := add_le_add (add_le_add h₁ ((le_add_left le_rfl).trans h₂)) h₃
  refine (hsum e₁ e₂ e₃).trans ?_
  have hC₃a : 0 ≤ C₃ * max (32 * z.m) z.η := mul_nonneg hC₃.le ha.1
  rw [hb,← ENNReal.ofReal_add hC₃a hC₃a,← ENNReal.ofReal_add (add_nonneg hC₃a hC₃a) hC₃a]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith only [mul_le_mul_of_nonneg_left ha32 hC₃.le,mul_nonneg hC₃.le hη₀,hη₀]

end Curvature.Strategy.Provisional
