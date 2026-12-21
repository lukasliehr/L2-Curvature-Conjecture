import Curvature.Registration.SmallGraph.Theorem
import Curvature.Registration.WaveHit.Basic
import Curvature.Geometry.Temporal.Orientation.Regularity

/-!
# Lorentz signature and time orientation on the model cylinder

For `st:fd217-1:registration`, a timelike time axis and positive
spatial hyperplane give exactly one negative direction. Reindex a
signed frame with that direction first. The constant time vector
orients the model on the whole open cylinder.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.EndModel

open Scalar (Target)
open Sobolev (axis)
open SmallGraph (cylinder openCylinder modelField)
local notation "D₄" => 𝓘(ℝ,Target)

private theorem negative_unique {G : Chart.Form Target}
    (hs : ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < G w w)
    {u v : Target} (hu : G u u = -1) (hv : G v v = -1)
    (huv : G u v = 0) (hvu : G v u = 0) : False := by
  have hn : u ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    norm_num at hu
  have ht : u 0 ≠ 0 := by
    intro he
    linarith [hs u he hn]
  let w := u 0 • v - v 0 • u
  have hw : w 0 = 0 := by simp [w,mul_comm]
  have h : G w w < 0 := by
    simp only [w,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hu,hv,huv,hvu]
    nlinarith [sq_pos_of_ne_zero ht,sq_nonneg (v 0)]
  have hw' : w ≠ 0 := by
    intro he
    rw [he,map_zero] at h
    exact h.false
  exact (hs w hw hw').not_ge h.le

private theorem lorentz_frame {n : ℕ} (t : Fin n) (G : Chart.Form Target)
    (ht : G (axis 0) (axis 0) < 0) (hs : ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < G w w)
    (b : Basis (Fin n) ℝ Target) (w : Fin n → ℝ) (hw : ∀ i, w i * w i = 1)
    (hb : ∀ i j, G (b i) (b j) = if i = j then w i else 0) :
    ∃ B : Basis (Fin n) ℝ Target, Observer.LorentzFrame G.toBilinForm B t := by
  have hp (i) : w i = 1 ∨ w i = -1 := by
    have := hw i
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq,one_mul] using this)
  have he : ∃ i, w i = -1 := by
    by_contra! h
    have h₀ : Observer.OrthoFrame G.toBilinForm b := fun i j => by
      rw [ContinuousLinearMap.toBilinForm_apply,hb,(hp i).resolve_right (h i)]
    have hn : (axis 0 : Target) ≠ 0 := by simp [axis]
    exact (h₀.pos hn).not_ge ht.le
  obtain ⟨i,hi⟩ := he
  have hsign (j : Fin n) : w j = if j = i then -1 else 1 := by
    by_cases h : j = i
    · simp [h,hi]
    rw [if_neg h]
    refine (hp j).resolve_right (fun hj => ?_)
    exact negative_unique hs (u := b i) (v := b j)
      (by rw [hb,if_pos rfl,hi]) (by rw [hb,if_pos rfl,hj])
      (by rw [hb,if_neg (Ne.symm h)]) (by rw [hb,if_neg h])
  let e := Equiv.swap i t
  have het : e i = t := Equiv.swap_apply_left _ _
  refine ⟨b.reindex e,fun j k => ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply,Basis.reindex_apply,Basis.reindex_apply,hb,hsign]
  simp only [e.symm.injective.eq_iff,Equiv.symm_apply_eq,het]

variable {a : ℝ} {G : Target → Chart.Form Target}

theorem chart_agrees (p : openCylinder a) :
    EqOn G (chartMetric D₄ (modelField a G) p) (cylinder a 6) := by
  intro x hx
  have hx' : x ∈ (chartAt Target p).target :=
    (SmallGraph.IdentityChart.target p).ge hx
  exact ((chartMetric_eq_coefficients (modelField a G) p hx').trans
    (SmallGraph.IdentityChart.coefficients_eq p (modelField a G) ⟨x,hx⟩)).symm

theorem smooth_model (hg : Chart.IsMetricOn G (cylinder a 6)) :
    SmoothMetric D₄ (modelField a G) := by
  refine ⟨fun p => hg.symm _ p.property,fun p => (hg.invertible _ p.property).injective,?_⟩
  intro p q _ i j
  refine ⟨cylinder a 6,_,hg.isOpen,p.property,
    (hg.smooth.clm_apply (contDiffOn_const (c := finBasis ℝ Target i))).clm_apply
      (contDiffOn_const (c := finBasis ℝ Target j)),?_⟩
  intro x hx
  dsimp only
  rw [chart_agrees q (G := G) hx.2]

theorem lorentzian (hg : Chart.IsMetricOn G (cylinder a 6)) (h : WaveHit.Model G a)
    (hs : ∀ y ∈ cylinder a 6, ∀ w : Target, w 0 = 0 → w ≠ 0 → 0 < G y w w) :
    IsLorentzian D₄ (modelField a G) := by
  have sm := smooth_model hg
  refine ⟨sm,by simp,fun q => ?_⟩
  obtain ⟨b,w,hw,hb⟩ := sm.exists_metric_frame q
  exact lorentz_frame _ (G q.val) (h.axis _ q.property) (hs _ q.property) b w hw hb

theorem constant_smooth (p : openCylinder a) (v : Target) :
    ContMDiffOn D₄ (D₄).tangent ∞
      (fun q : openCylinder a => (⟨q,v⟩ : TangentBundle D₄ (openCylinder a))) univ := by
  have hc := Coarea.TemporalSlab.constant_field_smooth (I := D₄) p v
  rw [SmallGraph.Past.ambient_source] at hc
  refine hc.congr (fun q _ => ?_)
  have he : (chartD D₄ p q).inverse v = v := by
    have hq : q ∈ (extChartAt D₄ p).source := by rw [SmallGraph.Past.ambient_source]; trivial
    exact (SmallGraph.Past.ambient_chartD p q _).symm.trans
      ((chartD_invertible D₄ hq).self_apply_inverse _)
  rw [he]

def orientation (h : WaveHit.Model G a) : DivCurl.TimeOrientation D₄ (modelField a G) where
  future q v := G q.val v v < 0 ∧ G q.val v (axis 0) < 0
  local_reference p :=
    ⟨univ,fun _ => axis 0,isOpen_univ,mem_univ _,constant_smooth p (axis 0),
      fun q _ => ⟨h.axis _ q.property,fun _ => Iff.rfl⟩⟩

theorem future (h : WaveHit.Model G a) (q : openCylinder a) :
    (orientation h).future q (axis 0) :=
  ⟨h.axis _ q.property,h.axis _ q.property⟩

theorem vacuum_model (hg : IsLorentzian D₄ (modelField a G))
    (hm : Chart.IsMetricOn G (cylinder a 6))
    (hv : ∀ x ∈ cylinder a 6, Chart.ricci G x = 0) :
    hg.toSmoothMetric.Vacuum := by
  have ha : HasChartExtensions D₄ D₄ (id : openCylinder a → openCylinder a) := by
    intro p q r _ _
    exact ⟨id,univ,isOpen_univ,mem_univ _,contDiffOn_id,
      fun _ _ _ => by rw [SmallGraph.Past.ambient_source]; trivial,fun _ _ _ => rfl⟩
  intro p
  have hp : MetricRepresentative D₄ (modelField a G) p p G (cylinder a 6) :=
    ⟨mem_extChartAt_source p,p.property,hm,fun _ hx => chart_agrees p hx.2⟩
  rw [hg.toSmoothMetric.ricciJet_eq ha hp,ricciJetInChart,Chart.covJet_zero,
    Function.comp_apply,hv _ hp.mem]
  rfl

end Curvature.Registration.EndModel
