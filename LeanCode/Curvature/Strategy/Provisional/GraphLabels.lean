import Curvature.Strategy.Provisional.AngularData
import Curvature.Strategy.Provisional.GraphOrientation
import Curvature.Strategy.Provisional.Transition

/-!
# Graph labels transported from the prepared cap

Lemma `st:fd152-2:graph`. The graph chart of the prepared cap is transported by the flow of nN and
the angular charts of the record have the same flow, so the transition does not depend on time. At
time zero the angular chart has the differential bounds `√(2Λ)` and the cap graph the bounds G of
the projection lemma. The transition and its inverse are bounded by `B = G√(2Λ)` and the comparison
is `2B²`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open NormalGraph (prefixConstant)
open Optical
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis join join_norm)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

private theorem symm_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E ≃ₘ[ℝ] F} (h : (f : E → F) = g) :
    (f.symm : F → E) = g.symm := funext fun x => by
  have hx := congrFun h (g.symm x)
  rw [g.apply_symm_apply] at hx
  exact (congrArg f.symm hx).symm.trans (f.symm_apply_apply _)

section Labels
variable {S Λ G : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ}

/-- The four bounds of the comparison of labels for a pair of transported charts. -/
structure LabelCharts.Bounded (L : LabelCharts h) (D : ℝ) : Prop where
  one : 1 ≤ D
  graph : ∀ σ θ, (L.graphChart σ θ).Comparison D
  angular : ∀ σ θ, (L.angularChart σ θ).Comparison D
  transition : ∀ σ θ, ∀ t ∈ Icc 0 S, ∀ q w : FaceLabels,
    ‖join (fderiv ℝ (L.transition σ θ t) q w)‖ ≤ D * ‖join w‖
  transition_symm : ∀ σ θ, ∀ t ∈ Icc 0 S, ∀ q w : FaceLabels,
    ‖join (fderiv ℝ (L.transition σ θ t).symm q w)‖ ≤ D * ‖join w‖

theorem LabelCharts.Bounded.comparison {o : T.slab.Oriented} {L : PrefixLabels h o} {D : ℝ}
    (H : L.toLabelCharts.Bounded D) : L.Comparison D :=
  ⟨H.one,H.graph,H.angular,H.transition,H.transition_symm⟩

theorem FaceChart.Comparison.mono {σ : Sign} {θ : Sphere} {C : FaceChart T σ θ} {D D' : ℝ}
    (hC : C.Comparison D) (h0 : 0 < D) (hD : D ≤ D') : C.Comparison D' := fun t ht q w => by
  have hw : 0 ≤ w.1^2 + ‖w.2‖^2 := by positivity
  obtain ⟨h₁,h₂⟩ := hC t ht q w
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ h0 hD) hw).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right hD hw)⟩

/-- Two transported charts with a common flow, an angular chart of comparison two and bounds G for
the graph at time zero have the comparison `2B²` with `B² = 2ΛG²`. -/
theorem LabelCharts.bounded (L : LabelCharts h) (hG : 1 ≤ G)
    (ha : ∀ σ θ, (L.angularChart σ θ).Comparison 2)
    (hg : ∀ σ θ q w, ‖fderiv ℝ (L.graph σ θ 0) q w‖ ≤ G * ‖join w‖)
    (hg' : ∀ σ θ x v, ‖join (fderiv ℝ (L.graph σ θ 0).symm x v)‖ ≤ G * ‖v‖) :
    L.Bounded (4*Λ*G^2) := by
  have h0 := zero_time T
  have hΛ : 1 ≤ Λ := h.one
  have hG0 : 0 ≤ G := by linarith
  set s := √(2*Λ) with hs
  have hs2 : s^2 = 2*Λ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hB : 1 ≤ G*s := one_le_mul_of_one_le_of_one_le hG hs1
  have hB2 : 4*Λ*G^2 = 2*(G*s)^2 := by rw [mul_pow,hs2]; ring
  have hBD : G*s ≤ 4*Λ*G^2 := by rw [hB2]; nlinarith
  have hD : 1 ≤ 4*Λ*G^2 := hB.trans hBD
  have h2 : (2:ℝ) ≤ 4*Λ*G^2 := by rw [hB2]; nlinarith
  -- the angular chart at time zero
  have a₁ (σ θ) (q w : FaceLabels) : ‖fderiv ℝ (L.angular σ θ 0) q w‖ ≤ s * ‖join w‖ := by
    have hm := (ha σ θ 0 h0 q w).2
    have hl := (h.comparison 0 h0 (L.angular σ θ 0 q) (fderiv ℝ (L.angular σ θ 0) q w)).1
    have hc : (L.angularChart σ θ).metric (0,q) w w = T.slab.slice (0,L.angular σ θ 0 q)
      (fderiv ℝ (L.angular σ θ 0) q w) (fderiv ℝ (L.angular σ θ 0) q w) := rfl
    rw [hc,← join_norm] at hm
    have h₁ := (inv_mul_le_iff₀ (by linarith)).mp (hl.trans hm)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow,hs2]
    linarith
  have a₂ (σ θ) (x v : Space) : ‖join (fderiv ℝ (L.angular σ θ 0).symm x v)‖ ≤ s * ‖v‖ := by
    have hm := (ha σ θ 0 h0 ((L.angular σ θ 0).symm x) (fderiv ℝ (L.angular σ θ 0).symm x v)).1
    have hl := (h.comparison 0 h0 x v).2
    have hd : spatialDeriv (L.angularChart σ θ).X (0,(L.angular σ θ 0).symm x)
        (fderiv ℝ (L.angular σ θ 0).symm x v) = v :=
      (L.angularChart σ θ).deriv_inverse h0 x v
    have hx : (L.angularChart σ θ).X (0,(L.angular σ θ 0).symm x) = x :=
      (L.angular σ θ 0).apply_symm_apply x
    rw [FaceChart.metric_apply,hd,hx,← join_norm] at hm
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow,hs2]
    linarith
  -- the transition
  have ht (σ θ) {t : ℝ} (ht : t ∈ Icc 0 S) : ⇑(L.transition σ θ t) = L.transition σ θ 0 :=
    funext (L.transition_time σ θ ht)
  have ht' (σ θ) {t : ℝ} (hr : t ∈ Icc 0 S) :
      ⇑(L.transition σ θ t).symm = (L.transition σ θ 0).symm := symm_congr (ht σ θ hr)
  have d₁ (σ θ) (q w : FaceLabels) : fderiv ℝ (L.transition σ θ 0) q w =
      fderiv ℝ (L.angular σ θ 0).symm (L.graph σ θ 0 q) (fderiv ℝ (L.graph σ θ 0) q w) :=
    DFunLike.congr_fun (fderiv_comp q
      ((L.angular σ θ 0).symm.contDiff.differentiable (by simp) (L.graph σ θ 0 q))
      ((L.graph σ θ 0).contDiff.differentiable (by simp) q)) w
  have d₂ (σ θ) (q w : FaceLabels) : fderiv ℝ (L.transition σ θ 0).symm q w =
      fderiv ℝ (L.graph σ θ 0).symm (L.angular σ θ 0 q) (fderiv ℝ (L.angular σ θ 0) q w) :=
    DFunLike.congr_fun (fderiv_comp q
      ((L.graph σ θ 0).symm.contDiff.differentiable (by simp) (L.angular σ θ 0 q))
      ((L.angular σ θ 0).contDiff.differentiable (by simp) q)) w
  have b₁ (σ θ) (q w : FaceLabels) :
      ‖join (fderiv ℝ (L.transition σ θ 0) q w)‖ ≤ G*s * ‖join w‖ := by
    rw [d₁]
    calc _ ≤ s * ‖fderiv ℝ (L.graph σ θ 0) q w‖ := a₂ σ θ _ _
      _ ≤ s * (G * ‖join w‖) := mul_le_mul_of_nonneg_left (hg σ θ q w) hs0
      _ = _ := by ring
  have b₂ (σ θ) (q w : FaceLabels) :
      ‖join (fderiv ℝ (L.transition σ θ 0).symm q w)‖ ≤ G*s * ‖join w‖ := by
    rw [d₂]
    calc _ ≤ G * ‖fderiv ℝ (L.angular σ θ 0) q w‖ := hg' σ θ _ _
      _ ≤ G * (s * ‖join w‖) := mul_le_mul_of_nonneg_left (a₁ σ θ q w) hG0
      _ = _ := by ring
  refine ⟨hD,fun σ θ t hr q w => ?_,fun σ θ => (ha σ θ).mono two_pos h2,
    fun σ θ t hr q w => ?_,fun σ θ t hr q w => ?_⟩
  · -- the graph metric is the image of the angular metric under the transition
    let Z := L.transition σ θ 0
    have he : (fun q => (L.graphChart σ θ).X (t,q)) =
        (fun q => (L.angularChart σ θ).X (t,q)) ∘ Z := by
      funext q
      exact (L.angular_transition σ θ hr q).symm
    have hd : spatialDeriv (L.graphChart σ θ).X (t,q) w =
        spatialDeriv (L.angularChart σ θ).X (t,Z q) (fderiv ℝ Z q w) := by
      change fderiv ℝ (fun q => (L.graphChart σ θ).X (t,q)) q w = _
      rw [he]
      exact DFunLike.congr_fun (fderiv_comp q
        (((L.angularChart σ θ).smooth.spatial hr).differentiable (by simp) (Z q))
        (Z.contDiff.differentiable (by simp) q)) w
    have hx : (L.graphChart σ θ).X (t,q) = (L.angularChart σ θ).X (t,Z q) := congrFun he q
    have hm : (L.graphChart σ θ).metric (t,q) w w =
        (L.angularChart σ θ).metric (t,Z q) (fderiv ℝ Z q w) (fderiv ℝ Z q w) := by
      rw [FaceChart.metric_apply,FaceChart.metric_apply,hd,hx]
    obtain ⟨l,u⟩ := ha σ θ t hr (Z q) (fderiv ℝ Z q w)
    rw [hm]
    rw [← join_norm] at l u ⊢
    have hB0 : 0 < G*s := by linarith
    have h₁ := b₁ σ θ q w
    have h₂ : ‖join w‖ ≤ G*s * ‖join (fderiv ℝ Z q w)‖ := by
      have hz : fderiv ℝ Z.symm (Z q) (fderiv ℝ Z q w) = w := by
        have hc := (Z.symm.contDiff.differentiable (by simp) (Z q)).hasFDerivAt.comp q
          (Z.contDiff.differentiable (by simp) q).hasFDerivAt
        have hi : ⇑Z.symm ∘ ⇑Z = id := funext Z.symm_apply_apply
        rw [hi] at hc
        exact DFunLike.congr_fun (hc.unique (hasFDerivAt_id q)) w
      have := b₂ σ θ (Z q) (fderiv ℝ Z q w)
      rwa [hz] at this
    have h₃ : ‖join (fderiv ℝ Z q w)‖^2 ≤ (G*s)^2 * ‖join w‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₄ : ‖join w‖^2 ≤ (G*s)^2 * ‖join (fderiv ℝ Z q w)‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    rw [hB2]
    constructor
    · refine le_trans ?_ l
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    · linarith
  · rw [ht σ θ hr]
    exact (b₁ σ θ q w).trans (mul_le_mul_of_nonneg_right hBD (norm_nonneg _))
  · rw [ht' σ θ hr]
    exact (b₂ σ θ q w).trans (mul_le_mul_of_nonneg_right hBD (norm_nonneg _))

end Labels

section Prefix
variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Graph and angular labels in prescribed bases.** The constants depend only on the preparation
and on the metric comparison Λ. -/
theorem exists_label_charts (P : Choices p) (Λ : ℝ) : ∃ a₂ D₀ : ℝ, a₂ ∈ Ioc 0 P.threshold ∧
    1 ≤ D₀ ∧ ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ a₂ →
      ∀ {S d : ℝ} {z : Sizes} (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) {K₀ : ℝ},
        AngularRecord I K₀ → ∀ plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
          ∃ L : LabelCharts (I.uniformDatum hc), L.plane = plane ∧ L.round = round ∧
            L.Bounded D₀ := by
  obtain ⟨ag,G,ha,hG,H⟩ := cap_projection_labels P.toPreparation
  refine ⟨ag,max 1 (4*Λ*G^2),ha,le_max_left _ _,fun D hs hD S d z I hc K₀ R plane round => ?_⟩
  have hΛ : 1 ≤ Λ := hc.one_le
  have h0 := zero_time I.transported
  choose g hg h₁ h₂ using fun (σ : Sign) (θ : Sphere) => H D hs hD σ θ (plane σ θ)
  let a (σ : Sign) (θ : Sphere) : FaceLabels ≃ₘ[ℝ] Space := (R.chart σ (round σ θ)).slice h0
  let L : LabelCharts (I.uniformDatum hc) := .ofInitial plane round g a
    (fun σ θ x => (hg σ θ x).trans
      (Prod.ext (I.capValues.v σ x θ).symm rfl))
    fun σ θ x => R.chart_inverse σ (round σ θ) h0 x
  have hL (σ θ) : L.graph σ θ 0 = (g σ θ).trans (((I.uniformDatum hc).isFlow σ θ).diffeo h0) :=
    dif_pos h0
  have hz (σ θ) : (L.graph σ θ 0 : FaceLabels → Space) = g σ θ := funext fun q => by
    rw [hL]
    exact ((I.uniformDatum hc).isFlow σ θ).initial (g σ θ q)
  have hz' (σ θ) : ((L.graph σ θ 0).symm : Space → FaceLabels) = (g σ θ).symm :=
    symm_congr (hz σ θ)
  have hB : L.Bounded (4*Λ*G^2) := by
    refine L.bounded hG (fun σ θ => R.comparison_of_labels (a := round σ θ)
      fun t ht x => L.angular_symm σ θ t ht x) (fun σ θ q w => ?_) fun σ θ x v => ?_
    · rw [hz]
      exact h₁ σ θ q w
    · rw [hz']
      exact h₂ σ θ x v
  refine ⟨L,rfl,rfl,?_⟩
  rwa [max_eq_right hB.one]

/-- **Lemma** `st:fd152-2:graph`. For the metric comparison `Λ = 2e^{2d_*}` there are a threshold
and a comparison constant depending only on the preparation and `d_*`. All small prefix inputs with
an angular record have oriented graph and angular labels with this comparison, in any choice of the
round bases. On each face the transition is `(c,y) ↦ (c,z(y))` at all times, the norms of the
pointwise time maximum are comparable, and the pointwise ray supremum of any magnitude is the same
in both charts. -/
theorem graph_labels (P : Choices p) (e : ℝ) : ∃ a₂ D₀ : ℝ, a₂ ∈ Ioc 0 P.threshold ∧ 1 ≤ D₀ ∧
    ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ a₂ →
      ∀ {S d : ℝ} {z : Sizes} (I : Inputs P D hs S d z)
        (hc : Compared I.toFramed (prefixConstant e)) {K₀ : ℝ}, AngularRecord I K₀ →
        ∀ round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ, ∃ L : I.Labels hc,
          L.round = round ∧ L.Comparison D₀ ∧ ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
            (∀ t ∈ Icc 0 S, ∀ y : R₂, L.transition σ θ t (c,y) = (c,L.planar σ θ c y)) ∧
            (∀ m : Event → ℝ, ContinuousOn m (faceSet I.transported σ θ c S) →
              ENNReal.ofReal D₀⁻¹ * L.graphMax σ θ c m ≤ L.angularMax σ θ c m ∧
                L.angularMax σ θ c m ≤ ENNReal.ofReal D₀ * L.graphMax σ θ c m) ∧
            ∀ r ≤ S, ∀ (q : ℝ≥0∞) (m : Event → ℝ),
              ⨆ y : R₂, eLpNorm (fun t => m ((L.graphChart σ θ).face c (t,y))) q
                  (volume.restrict (Icc 0 r)) =
                ⨆ z : R₂, eLpNorm (fun t => m ((L.angularChart σ θ).face c (t,z))) q
                  (volume.restrict (Icc 0 r)) := by
  obtain ⟨a₂,D₀,ha,hD₀,H⟩ := exists_label_charts P (prefixConstant e)
  refine ⟨a₂,D₀,ha,hD₀,fun D hs hD S d z I hc K₀ R round => ?_⟩
  have hp (σ : Sign) (θ : Sphere) : ∃ a : AngularBasis θ,
      ∀ C : FaceChart I.transported σ θ,
        (∀ x, C.inverse (0,x) = graphLabels I.transported σ a x) → C.Positive I.orientation := by
    refine exists_positive_basis (I.uniformDatum hc) I.orientation σ θ fun a => ?_
    let plane (σ' : Sign) (θ' : Sphere) : AngularBasis θ' := open Classical in
      if h : θ = θ' then h ▸ a else PhaseSlab.planeBasis θ'
    obtain ⟨L,hL,-,-⟩ := H D hs hD I hc R plane round
    refine ⟨L.graph σ θ 0,fun x => ?_⟩
    rw [L.graph_symm σ θ 0 (zero_time I.transported),(I.uniformDatum hc).back_zero,hL]
    exact congrArg (fun b => graphLabels I.transported σ b x) (dif_pos rfl)
  choose plane hplane using hp
  obtain ⟨L,hL,hr,hB⟩ := H D hs hD I hc R plane round
  let L' : I.Labels hc := { L with
    positive := fun σ θ => hplane σ θ _ fun x => by
      refine (L.graph_symm σ θ 0 (zero_time I.transported) x).trans ?_
      rw [(I.uniformDatum hc).back_zero,hL] }
  have hC : L'.Comparison D₀ := LabelCharts.Bounded.comparison (L := L') hB
  exact ⟨L',hr,hC,fun σ θ c => ⟨fun t ht y => L.transition_planar σ θ c ht y,
    fun m hm => L'.max_comparison hC σ θ c hm,fun r hr q m => L.ray_supremum σ θ c hr q m⟩⟩

end Prefix

end Curvature.Strategy.Provisional
