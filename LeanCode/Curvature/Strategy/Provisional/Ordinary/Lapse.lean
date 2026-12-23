import Curvature.Optical.Lapse.Bounds.Low
import Curvature.Strategy.Framed.Estimates.Acceleration
import Curvature.Strategy.Provisional.Ordinary.LapseFamily

/-!
# Lapse inputs and quantitative lapse bounds on a prefix

Lemma `st:fd152-2:lapse`. The constants depend on the comparisons `Λ = 2e^{2d_*}` and `D` only. The
product of small prefix inputs is lapse data of size `ℓ = 32m` below half of the threshold. The low
lapse bounds hold on every leaf and bound `∇log n` at every point. With `n ≤ 1` they give the
ambient rows, the supremum of `|∇n|` included. The section rows are the sectional estimates for the
chart families of the graph and angular labels.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Harmonic (volumeMeasure)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical
open Optical.Lapse (Framed arrayNorm_le_factor provisionalThreshold provisionalThreshold_mem slab)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event Sign)

section Rows
variable {S : ℝ} (B : Framed S)

/-- Bounds on all leaves bound the norm which is essentially uniform in time. -/
theorem mixed_top_le {ι : Type*} [Fintype ι] {U : ι → Event → ℝ} {q r : ℝ≥0∞}
    (h : ∀ (t : ℝ) (ht : t ∈ Icc 0 S), eLpNorm (fun x => len U (t,x)) q
      (volumeMeasure (B.leaf_riemannian ht)) ≤ r) : B.mixed ⊤ q U ≤ r :=
  Lapse.Data.time_sup fun t ht => (B.leafNorm_eq ht U).trans_le (h t ht)

/-- From `n ≤ 1` one has `|∇n| ≤ |∇log n|`. -/
theorem lapse_gradient_le {y : Event} (hy : y ∈ slab S) (hn : B.n y ≤ 1) :
    len (B.ds B.n) y ≤ len (B.ds (Real.log ∘ B.n)) y := by
  refine (arrayNorm_le_factor (c := 1) fun i => ?_).trans_eq (one_mul _)
  have h : B.ds (Real.log ∘ B.n) i y = B.aa i y := B.log_lapse hy i
  rw [B.ds_lapse hy,h,abs_mul,abs_of_pos (B.n_pos hy)]
  exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

end Rows

/-- The sectional conclusions of `st:first-optical:connection-lapse:estimates` with the right side
r, for one chart family of the level v. The sections are the surfaces `P_t` of the face with the
area `dA_t` and the flux measure is `n dt dA_t`. On a singleton the time integral vanishes and the
section norm is retained. -/
structure SectionLapse {S Λ a K s₀ s₁ : ℝ} {B : Lapse.Data S Λ a} (T : TransportedDatum S)
    (σ : Sign) (θ : Sphere) (v : ℝ) (Φ : B.ChartFamily K s₀ s₁) (r : ℝ≥0∞) : Prop where
  area : ∀ t ∈ Icc s₀ s₁, Φ.area v t = faceArea T σ θ v t
  flux : Φ.flux v = (faceMeasure T σ θ v S).restrict (Icc s₀ s₁ ×ˢ univ)
  bound : (⨆ t ∈ Icc s₀ s₁, Φ.sectionSize v t) +
    eLpNorm (B.gradientLength (B.dT B.n)) 2 (Φ.flux v) ≤ r
  singleton : s₀ = s₁ → eLpNorm (B.gradientLength (B.dT B.n)) 2 (Φ.flux v) = 0 ∧
    ⨆ t ∈ Icc s₀ s₁, Φ.sectionSize v t = Φ.sectionSize v s₀

variable {S Λ d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p}

namespace Inputs

variable {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hm : (1 + 2 * √2) * z.m ≤ a)

/-- The ambient rows of the lapse bounds from the low bounds on all leaves. -/
theorem ambient_le {C : ℝ} (hC : 0 ≤ C*a)
    (h : ∀ (t : ℝ) (ht : t ∈ Icc 0 S),
      eLpNorm ((I.leaf_riemannian ht).differentialNorm fun x => I.dT I.n (t,x)) 2
          (volumeMeasure (I.leaf_riemannian ht)) ≤ ENNReal.ofReal (C*a) ∧
        (∀ q : ℝ≥0∞, 2 ≤ q →
          eLpNorm ((I.leaf_riemannian ht).differentialNorm fun x => Real.log (I.n (t,x))) q
            (volumeMeasure (I.leaf_riemannian ht)) ≤ ENNReal.ofReal (C*a)) ∧
        ∀ x, (I.leaf_riemannian ht).differentialNorm (fun x => Real.log (I.n (t,x))) x ≤ C*a) :
    lapseAmbient I.toGeometry ≤ ENNReal.ofReal (4*(C*a)) := by
  have hl (t : ℝ) (ht : t ∈ Icc 0 S) :
      (I.leaf_riemannian ht).differentialNorm (fun x => Real.log (I.n (t,x))) =
        fun x => len (I.ds (Real.log ∘ I.n)) (t,x) :=
    funext fun x => I.differential_len I.toFramed.log_smooth ht x
  have hr (t : ℝ) (ht : t ∈ Icc 0 S) :
      (I.leaf_riemannian ht).differentialNorm (fun x => I.dT I.n (t,x)) =
        fun x => len (I.ds (I.dT I.n)) (t,x) :=
    funext fun x => I.differential_len (I.dT_smooth I.lapse_smooth) ht x
  have h₁ (q : ℝ≥0∞) (hq : 2 ≤ q) :
      I.mixed ⊤ q (I.ds (Real.log ∘ I.n)) ≤ ENNReal.ofReal (C*a) :=
    mixed_top_le I.toFramed fun t ht => hl t ht ▸ (h t ht).2.1 q hq
  have h₂ : I.mixed ⊤ 2 (I.ds (I.dT I.n)) ≤ ENNReal.ofReal (C*a) :=
    mixed_top_le I.toFramed fun t ht => hr t ht ▸ (h t ht).1
  have h₃ : ⨆ y ∈ slab S, ENNReal.ofReal (len (I.ds I.n) y) ≤ ENNReal.ofReal (C*a) := by
    refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
    refine (lapse_gradient_le I.toFramed hy (I.lapse y hy)).trans ?_
    exact (congrFun (hl y.1 hy.1) y.2).symm.trans_le ((h y.1 hy.1).2.2 y.2)
  have h₄ : ENNReal.ofReal (4*(C*a)) = ENNReal.ofReal (C*a) + ENNReal.ofReal (C*a) +
      ENNReal.ofReal (C*a) + ENNReal.ofReal (C*a) := by
    rw [← ENNReal.ofReal_add hC hC,← ENNReal.ofReal_add (by linarith) hC,
      ← ENNReal.ofReal_add (by linarith) hC]
    exact congrArg ENNReal.ofReal (by ring)
  rw [h₄]
  exact add_le_add (add_le_add (add_le_add (h₁ 3 (by norm_num)) (h₁ ⊤ le_top)) h₂) h₃

section Families
variable (ht : a ≤ provisionalThreshold Λ) {L : I.Labels hc} {K : ℝ} (H : L.Comparison K)
    (σ : Sign) (θ : Sphere) {s₀ s₁ : ℝ} (h₀ : 0 ≤ s₀) (h : s₀ ≤ s₁) (h₁ : s₁ ≤ S)

/-- The chart family of the graph labels `X^g` on a closed interval of times. -/
def graphFamily : (I.lapseData hc ha hm).ChartFamily K s₀ s₁ :=
  I.family hc ha hm ht (L.graphChart σ θ) (L.graph σ θ) (fun _ => rfl) (H.graph σ θ) H.one le_rfl
    h₀ h h₁

/-- The chart family of the angular labels `X^a` on a closed interval of times. -/
def angularFamily : (I.lapseData hc ha hm).ChartFamily K s₀ s₁ :=
  I.family hc ha hm ht (L.angularChart σ θ) (L.angular σ θ) (fun _ => rfl) (H.angular σ θ) H.one
    le_rfl h₀ h h₁

end Families
end Inputs

/-- **Lemma** `st:fd152-2:lapse`. The constant and the threshold depend on the choices, `d_*` and
the label comparison only. For `ℓ = 32m` the product is lapse data of size ℓ below its threshold,
and the lapse bounds hold. The ambient conclusion and the sectional conclusions at every level, for
both charts and all closed intervals of times, have right sides at most `Cm`. -/
theorem lapse_bounds (P : Choices p) (e D₀ : ℝ) : ∃ C a₄ : ℝ, 1 ≤ C ∧ 0 < a₄ ∧
    ∀ {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ} {z : Sizes}
      (I : Inputs P D hs S d z) (N : NormalRecord I e) (L : I.Labels N.comparison)
      (H : L.Comparison D₀), z.η ≤ a₄ →
      ∃ (ha : 32 * z.m ∈ Icc (0:ℝ) 1) (hm : (1 + 2 * √2) * z.m ≤ 32 * z.m)
        (ht : 32 * z.m < provisionalThreshold (prefixConstant e)),
        I.LapseBounded C ∧
        (I.lapseData N.comparison ha hm).ambientSize ≤ ENNReal.ofReal (C * z.m) ∧
        ∀ (σ : Sign) (θ : Sphere) (v s₀ s₁ : ℝ) (h₀ : 0 ≤ s₀) (h : s₀ ≤ s₁) (h₁ : s₁ ≤ S),
          SectionLapse I.transported σ θ v
              (I.graphFamily N.comparison ha hm ht.le H σ θ h₀ h h₁) (ENNReal.ofReal (C * z.m)) ∧
            SectionLapse I.transported σ θ v
              (I.angularFamily N.comparison ha hm ht.le H σ θ h₀ h h₁)
                (ENNReal.ofReal (C * z.m)) := by
  by_cases hΛ : 1 ≤ prefixConstant e
  swap
  · exact ⟨1,1,le_rfl,one_pos,fun I N => absurd N.comparison.one_le hΛ⟩
  by_cases hD : 1 ≤ D₀
  swap
  · exact ⟨1,1,le_rfl,one_pos,fun I N L H => absurd H.one hD⟩
  obtain ⟨C₁,hC₁,low⟩ := Lapse.lapse_low (prefixConstant e) hΛ
  obtain ⟨⟨C₂,hC₂,amb⟩,sect⟩ := Lapse.lapse_estimates (prefixConstant e) hΛ
  obtain ⟨C₃,hC₃,sect⟩ := sect D₀ hD
  have hη := provisionalThreshold_mem hΛ
  refine ⟨max 1 (max (128*C₁) (max (32*C₂) (32*C₃))),provisionalThreshold (prefixConstant e)/64,
    le_max_left _ _,div_pos hη.1 (by norm_num),fun {D hs S d z} I N L H hz => ?_⟩
  set C := max 1 (max (128*C₁) (max (32*C₂) (32*C₃))) with hC
  have l₁ : 128*C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have l₂ : 32*C₂ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have l₃ : 32*C₃ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm0 := z.m_mem.1
  have hmη := z.m_le
  have ht : 32 * z.m < provisionalThreshold (prefixConstant e) := by linarith [hη.1]
  have ha : 32 * z.m ∈ Icc (0:ℝ) 1 := ⟨by linarith,ht.le.trans hη.2⟩
  have hm : (1 + 2 * √2) * z.m ≤ 32 * z.m := mul_le_mul_of_nonneg_right array_factor hm0.le
  have le {x y : ℝ} (hxy : x = y * z.m) (hy : y ≤ C) :
      ENNReal.ofReal x ≤ ENNReal.ofReal (C * z.m) :=
    ENNReal.ofReal_le_ofReal (hxy.trans_le (mul_le_mul_of_nonneg_right hy hm0.le))
  have hsect (σ : Sign) (θ : Sphere) (v s₀ s₁ : ℝ) (h₀ : 0 ≤ s₀) (h : s₀ ≤ s₁) (h₁ : s₁ ≤ S) :
      SectionLapse I.transported σ θ v
          (I.graphFamily N.comparison ha hm ht.le H σ θ h₀ h h₁) (ENNReal.ofReal (C * z.m)) ∧
        SectionLapse I.transported σ θ v
          (I.angularFamily N.comparison ha hm ht.le H σ θ h₀ h h₁)
            (ENNReal.ofReal (C * z.m)) := by
    have hg := sect S _ (I.lapseData N.comparison ha hm) ht.le s₀ s₁
      (I.graphFamily N.comparison ha hm ht.le H σ θ h₀ h h₁) v
    have ha' := sect S _ (I.lapseData N.comparison ha hm) ht.le s₀ s₁
      (I.angularFamily N.comparison ha hm ht.le H σ θ h₀ h h₁) v
    exact ⟨⟨fun t hr => I.family_area N.comparison ha hm ht.le _ _ (fun _ => rfl) (H.graph σ θ)
          H.one le_rfl v h₀ h h₁ hr,
        I.family_flux N.comparison ha hm ht.le _ _ (fun _ => rfl) (H.graph σ θ) H.one le_rfl v h₀ h
          h₁,hg.1.trans (le (by ring) l₃),hg.2⟩,
      ⟨fun t hr => I.family_area N.comparison ha hm ht.le _ _ (fun _ => rfl) (H.angular σ θ)
          H.one le_rfl v h₀ h h₁ hr,
        I.family_flux N.comparison ha hm ht.le _ _ (fun _ => rfl) (H.angular σ θ) H.one le_rfl v h₀
          h h₁,ha'.1.trans (le (by ring) l₃),ha'.2⟩⟩
  refine ⟨ha,hm,ht,⟨le_max_left _ _,?_,fun σ θ v => ?_⟩,
    (amb S _ (I.lapseData N.comparison ha hm) ht.le).trans (le (by ring) l₂),hsect⟩
  · refine (I.ambient_le (C := C₁) (mul_nonneg hC₁.le ha.1) fun t hr => ?_).trans
      (le (by ring) l₁)
    obtain ⟨b₁,b₂,b₃⟩ := low S _ (I.lapseData N.comparison ha hm) ht.le t hr
    exact ⟨(le_add_self.trans le_self_add).trans b₁,b₂,b₃⟩
  · have hg := (hsect σ θ v 0 S le_rfl I.length.le le_rfl).1.bound
    refine le_trans (iSup₂_mono fun t hr => ?_) (le_self_add.trans hg)
    exact (I.family_section N.comparison ha hm ht.le _ _ (fun _ => rfl) (H.graph σ θ) H.one le_rfl v
      le_rfl I.length.le le_rfl hr).symm.le

end Curvature.Strategy.Provisional
