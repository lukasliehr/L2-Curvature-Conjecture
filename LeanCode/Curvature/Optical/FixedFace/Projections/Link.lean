import Curvature.Optical.FixedFace.Projections.Slab

/-!
# The projections of the spacetime connection in slab coordinates

For `st:fd109-1:projection-derivatives`. In the coordinates of the slab the slice projection of
`st:first-optical:cylinder-def` drops the time component and the screen projection also removes
the V component. So the derivatives `∇^E` and `∇^P` of the cylinder, on ambient fields and on
sections along the face, are the ones used in the projection bound. On moving section vectors the
connection of the plane energy is `∇^P` along the face.
-/

open Filter Function Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Projection

open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Cylinder (Base domain)
open Heat.Plane (X)
open NormalizedPhase (Product)
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

theorem slab_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} (a : F) :
    Slab.Smooth I (fun _ : ChartPoint => a) := fun _ _ =>
  ⟨univ,fun _ => a,isOpen_univ,mem_univ _,contDiffOn_const,.rfl⟩

section Sum

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ} (𝒜 : Cylinder.Data I g t u s u₀) {z : Base}

set_option backward.isDefEq.respectTransparency false

/-- The spacetime derivative of a finite combination of sections along the face. -/
theorem full_sum (hz : z ∈ domain s) {ι : Type*} (J : Finset ι) {c : ι → Base → ℝ}
    {F : ι → 𝒜.Section} (hc : ∀ i, DifferentiableWithinAt ℝ (c i) (domain s) z)
    (hF : ∀ i, DifferentiableWithinAt ℝ (𝒜.components (𝒜.Φ z) (F i)) (domain s) z) (Y : Base) :
    DifferentiableWithinAt ℝ (𝒜.components (𝒜.Φ z) fun y => ∑ i ∈ J, c i y • F i y)
        (domain s) z ∧ 𝒜.full (fun y => ∑ i ∈ J, c i y • F i y) z Y =
      ∑ i ∈ J, (fderivWithin ℝ (c i) (domain s) z Y • F i z + c i z • 𝒜.full (F i) z Y) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : 𝒜.components (𝒜.Φ z) (fun y => (0 : TangentSpace I (𝒜.Φ y))) = fun _ => 0 :=
      funext fun y => map_zero _
    have hd : DifferentiableWithinAt ℝ
        (𝒜.components (𝒜.Φ z) (fun y => (0 : TangentSpace I (𝒜.Φ y)))) (domain s) z := by
      rw [h0]
      exact differentiableWithinAt_const _
    refine ⟨hd,?_⟩
    have h := 𝒜.full_smul hz hd (c := fun _ => 0) (differentiableWithinAt_const _) Y
    simpa using h
  | insert a J ha ih =>
    have hd : DifferentiableWithinAt ℝ (𝒜.components (𝒜.Φ z) fun y => c a y • F a y)
        (domain s) z := by
      have he : (𝒜.components (𝒜.Φ z) fun y => c a y • F a y) =
          fun y => c a y • 𝒜.components (𝒜.Φ z) (F a) y := funext fun y => map_smul _ _ _
      rw [he]
      exact (hc a).smul (hF a)
    simp only [Finset.sum_insert ha]
    have he : (𝒜.components (𝒜.Φ z) fun y => c a y • F a y + ∑ i ∈ J, c i y • F i y) =
        fun y => 𝒜.components (𝒜.Φ z) (fun y => c a y • F a y) y +
          𝒜.components (𝒜.Φ z) (fun y => ∑ i ∈ J, c i y • F i y) y :=
      funext fun y => map_add _ _ _
    refine ⟨he ▸ hd.add ih.1,?_⟩
    rw [𝒜.full_add hz hd ih.1,𝒜.full_smul hz (hF a) (hc a),ih.2]

/-- The spacetime derivative of a moving combination of ambient fields. -/
theorem _root_.Curvature.Optical.Cylinder.Data.full_fields (hz : z ∈ domain s) {ι : Type*}
    [Fintype ι] {c : ι → Base → ℝ} {e : ι → ∀ p : M, TangentSpace I p}
    (hc : ∀ i, DifferentiableWithinAt ℝ (c i) (domain s) z) (he : ∀ i, SmoothField I (e i))
    (Y : Base) : 𝒜.full (fun y => ∑ i, c i y • 𝒜.restrict (e i) y) z Y =
      ∑ i, (fderivWithin ℝ (c i) (domain s) z Y • 𝒜.restrict (e i) z +
        c i z • 𝒜.full (𝒜.restrict (e i)) z Y) :=
  (full_sum 𝒜 hz Finset.univ (F := fun i => 𝒜.restrict (e i)) hc
    (fun i => 𝒜.restrict_diff (he i) hz) Y).2

end Sum

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs

/-- The slice projection of the cylinder drops the time component. -/
theorem slice_projection (q : Carrier B) (ξ : TangentSpace A q) :
    dι q ((𝓐).project q ξ) = (0,(dι q ξ).2) := by
  have hz := mem_slab q
  have hT : metric B q ξ (normal A (metric B) (clock B) q) = -(B.n (incl q) * (dι q ξ).1) := by
    rw [metric_apply,normal_eq,B.metric_symm hz,Charts.T_pair]
  change dι q (ξ + metric B q ξ (normal A (metric B) (clock B) q) •
    normal A (metric B) (clock B) q) = _
  rw [hT,map_add,map_smul,normal_eq]
  have hn := (B.n_pos hz).ne'
  refine Prod.ext ?_ ?_
  · change (dι q ξ).1 + -(B.n (incl q) * (dι q ξ).1) * (B.n (incl q))⁻¹ = 0
    field_simp
    ring
  · change (dι q ξ).2 + _ • (0 : ChartSpace) = _
    rw [smul_zero,add_zero]

/-- The screen projection of the cylinder also removes the V component. -/
theorem screen_projection (q : Carrier B) (ξ : TangentSpace A q) :
    dι q (((𝓐).screen q).proj ξ) =
      (0,orth (B.g (incl q)) (V B C.U (incl q)) (dι q ξ).2) := by
  have h := slice_projection C v hs q ξ
  have hN : metric B q (Cylinder.N A (metric B) (clock B) C.u q) ξ =
      B.g (incl q) (V B C.U (incl q)) (dι q ξ).2 := by
    rw [metric_apply,C.N_cylinder]
    simp [Lapse.Fields.metric_apply]
  have hp : ((𝓐).screen q).proj ξ = (𝓐).project q ξ -
      metric B q (Cylinder.N A (metric B) (clock B) C.u q) ξ •
        Cylinder.N A (metric B) (clock B) C.u q := by
    rw [Screen.proj_apply,Cylinder.Data.project,(𝓐).metric.symm q ξ]
    rfl
  rw [hp,map_sub,map_smul,h,hN,C.N_cylinder]
  refine Prod.ext ?_ rfl
  change (0:ℝ) - _ • (0:ℝ) = 0
  rw [smul_zero,sub_zero]

section Fields

variable {Y : ChartPoint → ChartSpace} (hY : Slab.Smooth (Icc 0 S) Y)
    {F : ∀ q : Carrier B, TangentSpace A q} (hF : ∀ q, dι q (F q) = (0,Y (incl q)))
include hY hF

theorem field_connection (q : Carrier B) (ξ : TangentSpace A q) :
    (dι q ((𝓐).metric.vectorDerivative F q ξ)).2 =
      vec (slice B.toFramed id (Lapse.slab S)) (Lapse.slab S) Y (incl q) (dι q ξ) := by
  have hz := mem_slab q
  have h := connection B (F := fun z => ((0:ℝ),Y z)) (NormalizedPhase.smooth_postcomp
    (a := fun y : ChartSpace => ((0:ℝ),y)) hY isOpen_univ (fun _ _ => mem_univ _)
      (contDiff_const.prodMk contDiff_id).contDiffOn) hF q ξ
  have h' := vec_along (B := B.toFramed) (φ := id) (D := Lapse.slab S) (x := incl q)
    ((hY.smooth _ hz).differentiableWithinAt (by simp)) (mapsTo_id _) differentiableWithinAt_id
      (B.unique _ hz) hz (dι q ξ)
  rw [slab_deriv B.length hz] at h'
  exact (congrArg Prod.snd h).trans h'.symm

/-- The slice projection of the spacetime derivative of a slice field. -/
theorem spatial_link (q : Carrier B) (ξ : TangentSpace A q) :
    dι q ((𝓐).spatialDerivative F q ξ) =
      (0,vec (slice B.toFramed id (Lapse.slab S)) (Lapse.slab S) Y (incl q) (dι q ξ)) := by
  rw [Cylinder.Data.spatialDerivative,slice_projection,field_connection C v hs hY hF]

/-- The screen projection of the spacetime derivative of a slice field. -/
theorem screen_link (q : Carrier B) (ξ : TangentSpace A q) :
    dι q ((𝓐).screenDerivative F q ξ) = (0,orth (B.g (incl q)) (V B C.U (incl q))
      (vec (slice B.toFramed id (Lapse.slab S)) (Lapse.slab S) Y (incl q) (dι q ξ))) := by
  rw [Cylinder.Data.screenDerivative,screen_projection,field_connection C v hs hY hF]

end Fields

/-! ## Sections along the face -/

section Basis

variable {ι : Type*} (b : Basis ι ℝ ChartPoint)

/-- The field of the manifold with the components of a fixed vector. -/
private def constant (B : Lapse.Data S Λ η) (ξ : ChartPoint) (q : Carrier B) : TangentSpace A q :=
  FixedFace.pull B q ξ

private theorem constant_smooth (ξ : ChartPoint) : SmoothField A (constant B ξ) :=
  Ambient.smooth_field (P := product B) (F := fun _ => ξ) (slab_const _) fun q => dι_pull B q _

private theorem constant_full (hz : z ∈ domain s) (ξ : ChartPoint) (Y : Base) :
    dι (C.face v z) ((𝓐).full ((𝓐).restrict (constant B ξ)) z Y) =
      B.Γ (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z Y) ξ := by
  have h₁ : dι (C.face v z) ((𝓐).full ((𝓐).restrict (constant B ξ)) z Y) = dι (C.face v z)
      ((𝓐).metric.vectorDerivative (constant B ξ) (C.face v z) ((𝓐).push z Y)) :=
    congrArg (dι (C.face v z))
      ((𝓐).full_restrict (Y := constant B ξ) (constant_smooth ξ) hz Y)
  have h₂ : dι (C.face v z)
      ((𝓐).metric.vectorDerivative (constant B ξ) (C.face v z) ((𝓐).push z Y)) =
        B.derivative (fun _ => ξ) (incl (C.face v z)) (dι (C.face v z) ((𝓐).push z Y)) :=
    connection B (F := fun _ => ξ) (slab_const _) (fun q => dι_pull B q _) (C.face v z)
      ((𝓐).push z Y)
  have h₃ : dι (C.face v z) ((𝓐).push z Y) = fderivWithin ℝ (C.faceIn v) (domain s) z Y :=
    C.face_deriv v hs hz Y
  rw [h₁,h₂,h₃,Lapse.Fields.derivative,add_apply,fderivWithin_const_apply,zero_apply,zero_add,
    C.incl_face v (Charts.times_mem hs hz)]
  rfl

private theorem full_basis [Fintype ι] (hz : z ∈ domain s) {W : Base → ChartPoint}
    (hW : DifferentiableWithinAt ℝ W (domain s) z) (Y : Base) :
    dι (C.face v z) ((𝓐).full (fun y => FixedFace.pull B (C.face v y) (W y)) z Y) =
      ∑ i, (fderivWithin ℝ (fun y => b.repr (W y) i) (domain s) z Y • b i +
        b.repr (W z) i • B.Γ (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z Y)
          (b i)) := by
  have hc (i : ι) : DifferentiableWithinAt ℝ (fun y => b.repr (W y) i) (domain s) z :=
    (b.coord i).toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt z hW
  have hsum : (fun y => FixedFace.pull B (C.face v y) (W y)) =
      fun y => ∑ i, b.repr (W y) i • (𝓐).restrict (constant B (b i)) y := by
    funext y
    conv_lhs => rw [← b.sum_repr (W y),map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hsum,(𝓐).full_fields (e := fun i => constant B (b i)) hz hc
    (fun i => constant_smooth (b i)) Y]
  refine (map_sum (dι (C.face v z)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (map_add (dι (C.face v z)) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact (map_smul (dι (C.face v z)) _ _).trans
      (congrArg (_ • ·) (dι_pull B (C.face v z) (b i)))
  · exact (map_smul (dι (C.face v z)) _ _).trans
      (congrArg (_ • ·) (constant_full C v hs hz (b i) Y))

end Basis

/-- The spacetime derivative of a section along the face in the coordinates of the slab. -/
theorem full_link (hz : z ∈ domain s) {W : Base → ChartPoint}
    (hW : DifferentiableWithinAt ℝ W (domain s) z) (Y : Base) :
    dι (C.face v z) ((𝓐).full (fun y => FixedFace.pull B (C.face v y) (W y)) z Y) =
      fderivWithin ℝ W (domain s) z Y +
        B.Γ (C.faceIn v z) (fderivWithin ℝ (C.faceIn v) (domain s) z Y) (W z) := by
  let b := finBasis ℝ ChartPoint
  rw [full_basis C v hs b hz hW,Finset.sum_add_distrib]
  have hh (i : Fin (finrank ℝ ChartPoint)) :
      fderivWithin ℝ (fun y => b.repr (W y) i) (domain s) z Y =
        b.repr (fderivWithin ℝ W (domain s) z Y) i :=
    DFunLike.congr_fun (((b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt z
      hW.hasFDerivWithinAt).fderivWithin (Charts.domain_unique hs z hz)) Y
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_congr rfl fun i _ => by rw [hh i]]
    exact b.sum_repr _
  · conv_rhs => rw [← b.sum_repr (W z),map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

/-- The differential of the section chart with values in the slice vectors. -/
def slope (z : Base) : X →L[ℝ] ChartSpace :=
  (ContinuousLinearMap.snd ℝ ℝ ChartSpace).comp (C.tangent v z)

theorem tangent_eq (z : Base) (w : X) : C.tangent v z w = (0,slope C v z w) := rfl

include hs in
theorem slope_smooth : ContDiffOn ℝ ∞ (slope C v) (domain s) :=
  contDiffOn_const.clm_comp (C.tangent_smooth v hs)

/-- On moving section vectors the connection of the plane energy is `∇^P` along the face. -/
theorem slope_vectorCov (hz : z ∈ domain s) {Y : Base → X}
    (hY : DifferentiableWithinAt ℝ Y (domain s) z) (W : Base) :
    slope C v z (vectorCov (𝓗) Y z W) =
      orth (B.g (C.faceIn v z)) (V B C.U (C.faceIn v z))
        (vec (slice B.toFramed (C.faceIn v) (domain s)) (domain s)
          (fun y => slope C v y (Y y)) z W) := by
  have hi := C.incl_face v (Charts.times_mem hs hz)
  have hd : DifferentiableWithinAt ℝ (fun y => slope C v y (Y y)) (domain s) z :=
    ((slope_smooth C v hs z hz).differentiableWithinAt (by simp)).clm_apply hY
  have h := congrArg (dι (C.face v z)) (C.lift_vectorCov v hs hz hY W)
  have hc : (𝓐).full (fun y => (𝓐).lift y (Y y)) z W =
      (𝓐).full (fun y => FixedFace.pull B (C.face v y) (0,slope C v y (Y y))) z W := by
    refine (𝓐).full_congr hz ?_ W
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h' := congrArg (FixedFace.pull B (C.face v y)) (C.cylinder_lift v hs hy (Y y))
    rw [pull_dι] at h'
    exact h'
  have hf := full_link C v hs hz (W := fun y => ((0:ℝ),slope C v y (Y y)))
    ((differentiableWithinAt_const _).prodMk hd) W
  have hp := screen_projection C v hs (C.face v z)
    ((𝓐).full (fun y => (𝓐).lift y (Y y)) z W)
  rw [hc,hf,hi] at hp
  have he : fderivWithin ℝ (fun y => ((0:ℝ),slope C v y (Y y))) (domain s) z W =
      (0,fderivWithin ℝ (fun y => slope C v y (Y y)) (domain s) z W) :=
    DFunLike.congr_fun (((hasFDerivWithinAt_const (0:ℝ) z _).prodMk
      hd.hasFDerivWithinAt).fderivWithin (Charts.domain_unique hs z hz)) W
  rw [he] at hp
  have hl := (C.cylinder_lift v hs hz (vectorCov (𝓗) Y z W)).symm.trans (h.trans
    ((congrArg (fun ξ => dι (C.face v z) (((𝓐).screen (C.face v z)).proj ξ)) hc).trans hp))
  exact congrArg Prod.snd hl

end Curvature.Optical.FixedFace.Projection
