import Curvature.Strategy.FaceRecords.Link
import Curvature.Strategy.Provisional.Ordinary.FaceData

/-!
# The first energies of the signed faces of a prefix

For `st:fd152-4:traces`. A transported chart of a face gives both a chart of the signed face and
fixed face charts of the lapse data. The two planes have the same section metrics, lapse and time
connection in the same planar labels, and their seven ordinary fields agree. Hence the sum of the
seven energies of the signed face is the intrinsic sum of the prefix.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

attribute [local instance] Curvature.Time.Domain.charts Curvature.Time.Domain.manifold

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Heat.Plane (X)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.AngularGeometry (one two one_apply two_apply)
open Optical.FixedFace (form_bilinear form_covector form_scalar)
open Optical.Lapse (Framed UniformProduct slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Optical.PlaneEnergy (Relabel)
open Optical.RaySup (strip)
open Sharp.Frame (SlabField)

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} {c : Extension.Classical.Choices} {A₁ : Extension.Classical.Setup c}
    {p : Parameters A₁} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes} {I : Inputs P D hs S d z} {Λ K₀ : ℝ}

/-- The phase of linked charts is the transported phase of the sign. -/
theorem Inputs.FaceLink.phase_eq {hc : Compared I.toFramed Λ} {a K : ℝ} {ha : a ∈ Icc (0:ℝ) 1}
    {hm : (1 + 2 * √2) * z.m ≤ a} {σ : Sign} {θ : Sphere} {C : FaceChart I.transported σ θ}
    {F : FixedFace.Charts (I.lapseData hc ha hm) K} {v : ℝ} (H : I.FaceLink hc ha hm C F v) :
    F.U = fun y => I.transported.v σ y θ :=
  (neg_injective (H.opposite : -(fun y => I.transported.v σ y θ) = -F.U)).symm

namespace AngularRecord

variable (R : AngularRecord I K₀) (hc : Compared I.toFramed Λ) {σ : Sign} {θ : Sphere}
    {C : FaceChart I.transported σ θ} {K₁ : ℝ} (hK₁ : 1 ≤ K₁) (hC : C.Comparison K₁) {v : ℝ}
    {a K : ℝ} {ha : a ∈ Icc (0:ℝ) 1} {hm : (1 + 2 * √2) * z.m ≤ a}
    {F : FixedFace.Charts (I.lapseData hc ha hm) K} (H : I.FaceLink hc ha hm C F v)
    {x : ℝ × X}

local notation "𝓒" => R.signedChart hc C hK₁ hC v
local notation "𝓗" => F.plane v I.full_interval

include H

/-- The points of the signed chart in the coordinates of the slab. -/
theorem link_point (hx : x ∈ strip S) : incl (C.point v x) = F.faceIn v x :=
  (C.incl_point v hx).trans (H.point x).symm

/-- The tangent vectors of the sections in the coordinates of the slab. -/
theorem link_tangent (hx : x ∈ strip S) (w : X) :
    dι (C.point v x) ((𝓒).E x w) = (0,FixedFace.Projection.slope F v x w) := by
  have h₁ : dι (C.point v x) ((𝓒).E x w) = fderivWithin ℝ (C.face v) (strip S) x (0,w) :=
    C.point_deriv v hx (0,w)
  have h₂ : F.faceIn v = C.face v := funext H.point
  rw [h₁,← h₂]
  exact F.faceIn_space v I.full_interval hx w

/-- The two section metrics agree. -/
theorem link_metric {K' : ℝ} (hK : K₁ ≤ K') (h₂ : 2 ≤ K') (hx : x ∈ strip S) (w w' : X) :
    (((𝓒).traces hK h₂).plane.P x.1).g x.2 w w' = ((𝓗).P x.1).g x.2 w w' := by
  have h₁ := (𝓒).plane_metric hK h₂ hx w w'
  have h₃ : ((𝓗).P x.1).g x.2 = F.gamma v x := F.sections_eq v I.full_interval hx.1 x.2
  have h₄ : (I.uniform hc).field (C.point v x) ((𝓒).E x w) ((𝓒).E x w') =
      I.metric (incl (C.point v x)) (dι (C.point v x) ((𝓒).E x w))
        (dι (C.point v x) ((𝓒).E x w')) := rfl
  refine (h₁.trans h₄).trans ?_
  rw [R.link_tangent hc hK₁ hC H hx,R.link_tangent hc hK₁ hC H hx,link_point hc H hx,h₃]
  rfl

/-- The lapse functions agree. -/
theorem link_lapse {K' : ℝ} (hK : K₁ ≤ K') (h₂ : 2 ≤ K') (hx : x ∈ strip S) :
    ((𝓒).traces hK h₂).n x = I.n (F.faceIn v x) := by
  refine ((𝓒).read_lapse hK h₂ hx).trans (((I.uniform hc).lapse_eq _).trans ?_)
  exact congrArg I.n (link_point hc H hx)

/-- The null second forms agree. -/
theorem link_shear (hx : x ∈ strip S) (w w' : X) :
    (R.signedFaces hc).chi σ θ (C.point v x) ((𝓒).E x w) ((𝓒).E x w') = F.chi v x w w' := by
  rw [R.link_chi hc σ θ ha hm F H.phase_eq _ (R.link_tangent hc hK₁ hC H hx w)
    (R.link_tangent hc hK₁ hC H hx w'),link_point hc H hx]
  rfl

/-- **The two planes of a transported chart.** The identity of the planar labels identifies the
section metrics, the lapse and the time connections. -/
def faceRelabel {K' : ℝ} (hK : K₁ ≤ K') (h₂ : 2 ≤ K') :
    Relabel ((𝓒).traces hK h₂).plane (𝓗) where
  map := Diffeomorph.refl 𝓘(ℝ,X) X ∞
  metric t ht y u w := by
    have hf : fderiv ℝ (Diffeomorph.refl 𝓘(ℝ,X) X ∞) y = .id ℝ X := fderiv_id
    rw [hf]
    exact R.link_metric hc hK₁ hC H hK h₂ (x := (t,y)) ⟨ht,mem_univ y⟩ u w
  lapse t ht y := R.link_lapse hc hK₁ hC H hK h₂ (x := (t,y)) ⟨ht,mem_univ y⟩
  connection t ht y w := by
    have hf : fderiv ℝ (Diffeomorph.refl 𝓘(ℝ,X) X ∞) y = .id ℝ X := fderiv_id
    rw [hf]
    have hx : ((t,y) : ℝ × X) ∈ strip S := ⟨ht,mem_univ y⟩
    let Q := (𝓗).P t
    let u₁ := ((𝓒).traces hK h₂).plane.A (t,y) w
    let u₂ := (𝓗).A (t,y) w
    have h (w' : X) : Q.g y u₁ w' = Q.g y u₂ w' := by
      refine (R.link_metric hc hK₁ hC H hK h₂ hx u₁ w').symm.trans
        (((𝓒).plane_connection hK h₂ hx w w').trans ?_)
      have hg : Q.g y = F.gamma v (t,y) := F.sections_eq v I.full_interval ht y
      rw [hg]
      refine Eq.trans ?_ (F.drift_pair v (z := (t,y)) ht w w').symm
      exact congrArg₂ (· * ·) (((I.uniform hc).lapse_eq _).trans
        (congrArg I.n (link_point hc H hx))) (R.link_shear hc hK₁ hC H hx w w')
    have h₀ : Q.g y (u₁ - u₂) (u₁ - u₂) = 0 := by
      have e : Q.g y (u₁ - u₂) (u₁ - u₂) = Q.g y u₁ (u₁ - u₂) - Q.g y u₂ (u₁ - u₂) :=
        DFunLike.congr_fun ((Q.g y).map_sub u₁ u₂) (u₁ - u₂)
      rw [e,h,sub_self]
    exact sub_eq_zero.mp (by_contra fun hne => (Q.positive y (u₁ - u₂) hne).ne' h₀)

variable {K' : ℝ} (hK : K₁ ≤ K') (h₂ : 2 ≤ K')

/-- Covector fields of the slab with the same values on slice vectors correspond. -/
theorem rel_covector {α : ℝ × X → X →L[ℝ] ℝ}
    {ℓ : ∀ q : I.times × Space, TangentSpace A q →L[ℝ] ℝ} (hα : ContDiffOn ℝ ∞ α (strip S))
    (hi : ∀ y ∈ FixedFace.Traces.openStrip S, ∀ w, α y w = ℓ (C.point v y) ((𝓒).E y w))
    (hℓ : ∀ Y, SmoothField A Y → SmoothScalar A fun q => ℓ q (Y q))
    {β : Bel.ChartPoint → Bel.ChartSpace →L[ℝ] ℝ}
    (h : ∀ (q : I.times × Space) (y : TangentSpace A q) (w : Space), dι q y = (0,w) →
      ℓ q y = β (incl q) w) :
    (R.faceRelabel hc hK₁ hC H hK h₂).Rel (FixedFace.covector α)
      (F.faceField v fun q => one (β q)) := by
  intro y hy w
  have hf : fderiv ℝ (Diffeomorph.refl 𝓘(ℝ,X) X ∞) y.2 = .id ℝ X := fderiv_id
  change PlaneEnergy.form (FixedFace.covector α y) w = PlaneEnergy.form
    (F.faceField v (fun q => one (β q)) y)
      (fun i => fderiv ℝ (Diffeomorph.refl 𝓘(ℝ,X) X ∞) y.2 (w i))
  rw [hf,form_covector,F.form_faceField,one_apply]
  refine ((𝓒).read_one hα hi hℓ hy (w 0)).trans
    ((h _ _ _ (R.link_tangent hc hK₁ hC H hy (w 0))).trans ?_)
  rw [link_point hc H hy]
  rfl

/-- Bilinear fields of the slab with the same values on slice vectors correspond. -/
theorem rel_form {G : ℝ × X → Chart.Form X}
    {ℓ : ∀ q : I.times × Space, TangentSpace A q →L[ℝ] TangentSpace A q →L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (strip S))
    (hi : ∀ y ∈ FixedFace.Traces.openStrip S, ∀ w w',
      G y w w' = ℓ (C.point v y) ((𝓒).E y w) ((𝓒).E y w'))
    (hℓ : ∀ Y Z, SmoothField A Y → SmoothField A Z → SmoothScalar A fun q => ℓ q (Y q) (Z q))
    {β : Bel.ChartPoint → Bel.ChartSpace →L[ℝ] Bel.ChartSpace →L[ℝ] ℝ}
    (h : ∀ (q : I.times × Space) (y y' : TangentSpace A q) (w w' : Space), dι q y = (0,w) →
      dι q y' = (0,w') → ℓ q y y' = β (incl q) w w') :
    (R.faceRelabel hc hK₁ hC H hK h₂).Rel (FixedFace.bilinear G)
      (F.faceField v fun q => two (β q)) := by
  intro y hy w
  have hf : fderiv ℝ (Diffeomorph.refl 𝓘(ℝ,X) X ∞) y.2 = .id ℝ X := fderiv_id
  change PlaneEnergy.form (FixedFace.bilinear G y) w = PlaneEnergy.form
    (F.faceField v (fun q => two (β q)) y)
      (fun i => fderiv ℝ (Diffeomorph.refl 𝓘(ℝ,X) X ∞) y.2 (w i))
  rw [hf,form_bilinear,F.form_faceField,two_apply]
  refine ((𝓒).read_two hG hi hℓ hy (w 0) (w 1)).trans
    ((h _ _ _ _ _ (R.link_tangent hc hK₁ hC H hy (w 0))
      (R.link_tangent hc hK₁ hC H hy (w 1))).trans ?_)
  rw [link_point hc H hy]
  rfl

/-- Scalar fields of the slab with the same values correspond. -/
theorem rel_scalar {f : ℝ × X → ℝ} {u : I.times × Space → ℝ}
    (hf : EqOn f (fun y => u (C.point v y)) (strip S)) {β : Bel.ChartPoint → ℝ}
    (h : ∀ q, u q = β (incl q)) :
    (R.faceRelabel hc hK₁ hC H hK h₂).Rel (FixedFace.scalar f)
      (F.faceField v fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => Bel.ChartSpace) (β q)) := by
  intro y hy w
  change PlaneEnergy.form (FixedFace.scalar f y) w = PlaneEnergy.form
    (F.faceField v (fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => Bel.ChartSpace) (β q)) y)
      (fun i => fderiv ℝ (Diffeomorph.refl 𝓘(ℝ,X) X ∞) y.2 (w i))
  rw [form_scalar,F.form_faceField]
  refine (hf hy).trans ((h _).trans ?_)
  rw [link_point hc H hy]
  rfl

omit H in
/-- The energies of a signed face are the energies in the given transported chart. -/
theorem first_chart (i : Fin 7) : (R.signedFaces hc).firstEnergy σ θ v i =
    ((𝓒).traces hK h₂).plane.E (((𝓒).traces hK h₂).ordinary i).2 :=
  (SignedFaces.FaceChart.angular (R.signedFaces hc) σ θ (SignedFaces.planeBasis θ) v).energy_eq
    le_rfl (by norm_num) 𝓒 hK h₂ i

include hK₁ hC hK h₂

private theorem first_chi : (R.signedFaces hc).firstEnergy σ θ v 0 = (𝓗).E (F.shear v) := by
  let H₁ := (𝓒).traces hK h₂
  refine (R.first_chart hc hK₁ hC hK h₂ 0).trans (Eq.trans ?_ (congrArg (𝓗).E (F.shear_eq v)).symm)
  exact (R.rel_form hc hK₁ hC H hK h₂ H₁.chi_smooth (fun _ hz w w' =>
    (DFunLike.congr_fun (DFunLike.congr_fun (H₁.chi_inner hz) w) w').trans
      ((𝓒).pull_two hK h₂ (fun _ x y => (R.signedFaces hc).inner_chi σ θ x y) hz w w'))
    (fun _ _ => (R.signedFaces hc).smooth_chi σ θ)
    (fun q _ _ _ _ hy hy' => R.link_chi hc σ θ ha hm F H.phase_eq q hy hy')).energy
      (H₁.ordinary_smooth 0) (F.faceField_smooth v I.full_interval
        (FixedFace.Projection.two_smooth F.nullForm_smooth))

private theorem first_zeta : (R.signedFaces hc).firstEnergy σ θ v 1 = (𝓗).E (F.torsion v) := by
  let H₁ := (𝓒).traces hK h₂
  refine (R.first_chart hc hK₁ hC hK h₂ 1).trans ?_
  exact (R.rel_covector hc hK₁ hC H hK h₂ H₁.zeta_smooth (fun _ hz w =>
    (DFunLike.congr_fun (H₁.zeta_inner hz) w).trans
      ((𝓒).pull_one hK h₂ (fun _ x => (R.signedFaces hc).inner_zeta σ θ x) hz w))
    (fun _ => (R.signedFaces hc).smooth_zeta σ θ)
    (fun q _ _ hy => R.link_zeta hc σ θ ha hm F H.phase_eq q hy)).energy
      (H₁.ordinary_smooth 1) (F.torsion_smooth v I.full_interval)

private theorem first_second :
    (R.signedFaces hc).firstEnergy σ θ v 2 = (𝓗).E (F.energyField v 4) := by
  let H₁ := (𝓒).traces hK h₂
  refine (R.first_chart hc hK₁ hC hK h₂ 2).trans ?_
  exact (R.rel_form hc hK₁ hC H hK h₂ H₁.kP_smooth (fun _ hz w w' =>
    (DFunLike.congr_fun (DFunLike.congr_fun (H₁.kP_inner hz) w) w').trans
      ((𝓒).pull_two hK h₂ (fun _ x y => (R.signedFaces hc).inner_kP σ θ x y) hz w w'))
    (fun _ _ => (I.uniform hc).smooth_second)
    (fun q _ _ _ _ hy hy' => link_second hc ha hm q hy hy')).energy
      (H₁.ordinary_smooth 2) (F.energyField_smooth v I.full_interval 4)

private theorem first_kappa :
    (R.signedFaces hc).firstEnergy σ θ v 3 = (𝓗).E (F.energyField v 0) := by
  let H₁ := (𝓒).traces hK h₂
  refine (R.first_chart hc hK₁ hC hK h₂ 3).trans ?_
  exact (R.rel_covector hc hK₁ hC H hK h₂ H₁.kappa_smooth (fun _ hz w =>
    (DFunLike.congr_fun (H₁.kappa_inner hz) w).trans
      ((𝓒).pull_one hK h₂ (fun _ x => (R.signedFaces hc).inner_kappa σ θ x) hz w))
    (fun _ => (R.signedFaces hc).smooth_kappa σ θ)
    (fun q _ _ hy => R.link_kappa hc σ θ ha hm F H.phase_eq q hy)).energy
      (H₁.ordinary_smooth 3) (F.energyField_smooth v I.full_interval 0)

private theorem first_kappaBar :
    (R.signedFaces hc).firstEnergy σ θ v 4 = (𝓗).E (F.energyField v 1) := by
  let H₁ := (𝓒).traces hK h₂
  refine (R.first_chart hc hK₁ hC hK h₂ 4).trans ?_
  exact (R.rel_covector hc hK₁ hC H hK h₂ H₁.kappaBar_smooth (fun _ hz w =>
    (DFunLike.congr_fun (H₁.kappaBar_inner hz) w).trans
      ((𝓒).pull_one hK h₂ (fun _ x => (R.signedFaces hc).inner_kappaBar σ θ x) hz w))
    (fun _ => (R.signedFaces hc).smooth_kappaBar σ θ)
    (fun q _ _ hy => R.link_kappaBar hc σ θ ha hm F H.phase_eq q hy)).energy
      (H₁.ordinary_smooth 4) (F.energyField_smooth v I.full_interval 1)

private theorem first_d :
    (R.signedFaces hc).firstEnergy σ θ v 5 = (𝓗).E (F.energyField v 2) := by
  let H₁ := (𝓒).traces hK h₂
  refine (R.first_chart hc hK₁ hC hK h₂ 5).trans ?_
  exact (R.rel_scalar hc hK₁ hC H hK h₂ ((𝓒).read_eq hK h₂ ((R.signedFaces hc).inner_d σ θ)
    (Coarea.scalar_contMDiff ((R.signedFaces hc).smooth_d σ θ)).continuous)
    (fun q => R.link_d hc σ θ ha hm F H.phase_eq q)).energy
      (H₁.ordinary_smooth 5) (F.energyField_smooth v I.full_interval 2)

private theorem first_nu :
    (R.signedFaces hc).firstEnergy σ θ v 6 = (𝓗).E (F.energyField v 3) := by
  let H₁ := (𝓒).traces hK h₂
  refine (R.first_chart hc hK₁ hC hK h₂ 6).trans ?_
  exact (R.rel_scalar hc hK₁ hC H hK h₂ ((𝓒).read_eq hK h₂ ((R.signedFaces hc).inner_nu σ θ)
    (Coarea.scalar_contMDiff ((R.signedFaces hc).smooth_nu σ θ)).continuous)
    (fun q => R.link_nu hc σ θ ha hm F H.phase_eq q)).energy
      (H₁.ordinary_smooth 6) (F.energyField_smooth v I.full_interval 3)

omit hK h₂ in
/-- **The sum of the first energies.** The seven energies of a signed face of the prefix add up to
the intrinsic sum `Σ E(F)` over the same face. -/
theorem first_energies : ∑ i, (R.signedFaces hc).firstEnergy σ θ v i =
    sevenEnergies I.transported σ θ v S := by
  have hK : K₁ ≤ max K₁ 2 := le_max_left _ _
  have h₂ : (2:ℝ) ≤ max K₁ 2 := le_max_right _ _
  rw [H.seven,Fin.sum_univ_seven,Fin.sum_univ_five,R.first_chi hc hK₁ hC H hK h₂,
    R.first_zeta hc hK₁ hC H hK h₂,R.first_second hc hK₁ hC H hK h₂,
    R.first_kappa hc hK₁ hC H hK h₂,R.first_kappaBar hc hK₁ hC H hK h₂,
    R.first_d hc hK₁ hC H hK h₂,R.first_nu hc hK₁ hC H hK h₂]
  ring

end AngularRecord

end Curvature.Strategy.Provisional
