import Curvature.Strategy.Provisional.Labels

/-!
# Oriented projection bases of the graph charts

For `st:fd152-2:graph`. On the cap the volume of T, N and the two coordinate vectors of a full chart
is continuous and nowhere zero on the connected label space, so it has one sign. Reversing the
second vector of the projection basis reverses the sign. Hence every sign and angle has a projection
basis for which the graph chart is positive.
-/

open Filter Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open NormalFoliation.OrientedVolume (timeFirst)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase (AngularBasis)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)
local notation "std" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {S Λ : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}

/-- The adapted volume of continuous vector fields along a continuous map into the closed slab is
continuous. -/
theorem volume_continuous {Y : Type*} [TopologicalSpace Y] (o : T.slab.Oriented) {f : Y → Event}
    {X : Fin 4 → Y → ℝ × Space} (hf : Continuous f) (hm : ∀ y, (f y).1 ∈ Icc 0 S)
    (hX : ∀ i, Continuous (X i)) : Continuous fun y => T.slab.volume o (f y) fun i => X i y := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  let χ := chartAt Space (f y).2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas (f y).2
  obtain ⟨s,hs⟩ := volume_near (D := T.slab) o hχ (hm y) (mem_chart_source _ _)
  have ht : Tendsto f (𝓝 y) (𝓝[(Time.Domain.closedInterval T.pos).carrier ×ˢ univ] (f y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt,.of_forall fun y => ⟨hm y,mem_univ _⟩⟩
  have hd : Continuous fun y => T.slab.density o.basis χ (f y) :=
    (smooth_density o.basis hχ).continuousOn.comp_continuous hf
      fun y => ⟨⟨hm y,mem_univ _⟩,mem_univ _,mem_univ _⟩
  have hb : Continuous fun y => (timeFirst o.basis).det fun i => X i y := by
    have he (y : Y) : (timeFirst o.basis).det (fun i => X i y) =
        ((timeFirst o.basis).toMatrix fun i => X i y).det := Basis.det_apply _ _
    simp only [he]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((timeFirst o.basis).coord i).continuous_of_finiteDimensional.comp (hX j)
  refine ((continuous_const (y := s)).mul (hd.mul hb)).continuousAt.congr ?_
  filter_upwards [ht.eventually hs] with y' hy'
  refine Eq.symm ((hy' _).trans ?_)
  have hF : frame χ (f y') ∘ (fun i => X i y') = fun i => X i y' := by
    funext i
    change ((X i y').1,mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,Space) χ (f y').2 (X i y').2) = X i y'
    rw [show ⇑χ = id from rfl,mfderiv_id]
    rfl
  rw [hF]
  rfl

namespace FaceChart
variable (C : FaceChart T σ θ) (o : T.slab.Oriented)

/-- The volume of T, N and the coordinate vectors `∂_y` on the cap. -/
def capVolume (q : FaceLabels) : ℝ :=
  screenVolume T o σ θ (0,C.X (0,q)) (C.tangent (0,q) 0) (C.tangent (0,q) 1)

theorem capVolume_ne (q : FaceLabels) : C.capVolume o q ≠ 0 := fun h => by
  have h₁ := screenVolume_pair o (p := (0,C.X (0,q))) (zero_time T)
    (C.rootFrame_pair (zero_time T) q)
  rw [C.rootFrame_volume] at h₁
  change (_ * C.capVolume o q)^2 = 1 at h₁
  rw [h,mul_zero] at h₁
  norm_num at h₁

theorem capVolume_continuous (h : UniformDatum T Λ) : Continuous (C.capVolume o) := by
  have h0 := zero_time T
  have hX : Continuous fun q => C.X (0,q) := (C.smooth.spatial h0).continuous
  have hn : Continuous fun x : Space => T.slab.n (0,x) :=
    ((slab_lapse_smooth T).spatial h0).continuous
  have hp (x : Space) : T.slab.n (0,x) ≠ 0 := (T.slab.positive 0 h0 x).ne'
  have hV : Continuous fun x : Space => T.V σ (0,x) θ := by
    have hr : Continuous fun x : Space => rayVelocity T σ θ (0,x) :=
      ((h.velocity_smooth σ θ).spatial h0).continuous
    refine ((hn.inv₀ hp).smul hr).congr fun x => ?_
    exact inv_smul_smul₀ (hp x) _
  have hN : Continuous fun x : Space => (T.phase σ).N (0,x) θ := by
    have he : (fun x : Space => (T.phase σ).N (0,x) θ) = fun x => (0,T.V σ (0,x) θ) :=
      funext fun x => T.phase_N (p := (0,x)) h0
    rw [he]
    exact continuous_const.prodMk hV
  have hT : Continuous fun x : Space => T.slab.T (0,x) := (hn.inv₀ hp).prodMk continuous_const
  have hD (i : Fin 2) : Continuous fun q => C.tangent (0,q) i :=
    continuous_const.prodMk
      (((C.smooth.spatial h0).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hc := volume_continuous o (f := fun q : FaceLabels => ((0:ℝ),C.X (0,q)))
    (X := ![fun q => T.slab.T (0,C.X (0,q)),fun q => (T.phase σ).N (0,C.X (0,q)) θ,
      fun q => C.tangent (0,q) 0,fun q => C.tangent (0,q) 1])
    (continuous_const.prodMk hX) (fun _ => h0) fun i => by
      fin_cases i
      exacts [hT.comp hX,hN.comp hX,hD 0,hD 1]
  refine hc.congr fun q => ?_
  refine congrArg (T.slab.volume o (0,C.X (0,q))) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The volume has one sign on the full chart. -/
theorem capVolume_sign (h : UniformDatum T Λ) : C.Positive o ∨ ∀ q, C.capVolume o q < 0 := by
  have hz (hl : ∃ q, C.capVolume o q ≤ 0) (hu : ∃ q, 0 ≤ C.capVolume o q) : False := by
    obtain ⟨q,hq⟩ := mem_range_of_exists_le_of_exists_ge (C.capVolume_continuous o h) hl hu
    exact C.capVolume_ne o q hq
  by_cases h₀ : ∃ q, C.capVolume o q ≤ 0
  · exact .inr fun q => not_le.mp fun hq => hz h₀ ⟨q,hq⟩
  · exact .inl ((C.positive_iff o).mpr fun q => not_le.mp fun hq => h₀ ⟨q,hq⟩)

variable {C o}

/-- The sign depends only on the chart at time zero. -/
theorem Positive.congr {C' : FaceChart T σ θ} (h : C.Positive o)
    (he : ∀ q, C'.X (0,q) = C.X (0,q)) : C'.Positive o := by
  refine (C'.positive_iff o).mpr fun q => ?_
  have hd : spatialDeriv C'.X (0,q) = spatialDeriv C.X (0,q) :=
    congrArg (fun f : FaceLabels → Space => fderiv ℝ f q) (funext he)
  have ht (i : Fin 2) : C'.tangent (0,q) i = C.tangent (0,q) i :=
    congrArg (fun L : FaceLabels →L[ℝ] Space => ((0:ℝ),L (0,std i))) hd
  rw [ht,ht,he]
  exact (C.positive_iff o).mp h q

end FaceChart

/-! ### Reversal of the second basis vector -/

/-- The reflection `(y₀,y₁) ↦ (y₀,-y₁)`. -/
def planeReflection : R₂ ≃ₗᵢ[ℝ] R₂ :=
  LinearIsometryEquiv.piLpCongrRight 2 ![.refl ℝ ℝ,.neg ℝ]

theorem planeReflection_zero (y : R₂) : planeReflection y 0 = y 0 := rfl

theorem planeReflection_one (y : R₂) : planeReflection y 1 = -y 1 := rfl

theorem planeReflection_twice (y : R₂) : planeReflection (planeReflection y) = y := by
  ext i
  fin_cases i
  · rfl
  · exact neg_neg (y 1)

/-- The basis with the reversed second vector. -/
def reverseBasis (a : AngularBasis θ) : AngularBasis θ := .ofRepr (a.repr.trans planeReflection)

theorem reverse_coordinates (a : AngularBasis θ) (x : Space) :
    planeCoordinates (reverseBasis a) x = planeReflection (planeCoordinates a x) := by
  rw [planeCoordinates_eq,planeCoordinates_eq]
  rfl

theorem reverse_labels (σ : Sign) (a : AngularBasis θ) (x : Space) :
    graphLabels T σ (reverseBasis a) x =
      ((graphLabels T σ a x).1,planeReflection (graphLabels T σ a x).2) :=
  Prod.ext rfl (reverse_coordinates a x)

namespace FaceChart

/-- The reversed chart of a negative chart is positive. -/
theorem positive_reverse {C C' : FaceChart T σ θ} {o : T.slab.Oriented}
    (hC : ∀ q, C.capVolume o q < 0)
    (h : ∀ q : FaceLabels, C'.X (0,q) = C.X (0,(q.1,planeReflection q.2))) : C'.Positive o := by
  refine (C'.positive_iff o).mpr fun q => ?_
  let ρ : FaceLabels ≃L[ℝ] FaceLabels :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr planeReflection.toContinuousLinearEquiv
  have hd (w : FaceLabels) : spatialDeriv C'.X (0,q) w = spatialDeriv C.X (0,ρ q) (ρ w) := by
    have hX := ((C.smooth.spatial (zero_time T)).differentiable (by simp) (ρ q)).hasFDerivAt
    have hc := hX.comp q ρ.hasFDerivAt
    have he : (fun q => C'.X (0,q)) = (fun q => C.X (0,q)) ∘ ρ := funext h
    change fderiv ℝ (fun q => C'.X (0,q)) q w = _
    rw [he,hc.fderiv]
    rfl
  have e0 : ρ ((0:ℝ),std 0) = (0,std 0) := by
    refine Prod.ext rfl ?_
    change planeReflection (std 0) = std 0
    ext i
    fin_cases i
    · rfl
    · change -(std 0) 1 = (std 0) 1
      simp
  have e1 : ρ ((0:ℝ),std 1) = -(0,std 1) := by
    refine Prod.ext neg_zero.symm ?_
    change planeReflection (std 1) = -std 1
    ext i
    fin_cases i
    · change (std 1) 0 = -(std 1) 0
      simp
    · rfl
  have t0 : C'.tangent (0,q) 0 = C.tangent (0,ρ q) 0 :=
    Prod.ext rfl ((hd _).trans (congrArg _ e0))
  have t1 : C'.tangent (0,q) 1 = -C.tangent (0,ρ q) 1 :=
    Prod.ext neg_zero.symm (((hd _).trans (congrArg _ e1)).trans (map_neg _ _))
  have hx : C'.X (0,q) = C.X (0,ρ q) := h q
  have hv : screenVolume T o σ θ (0,C.X (0,ρ q)) (C.tangent (0,ρ q) 0) (-C.tangent (0,ρ q) 1) =
      -C.capVolume o (ρ q) := by
    have hf := form_plane (T.slab.volume o (0,C.X (0,ρ q))) (T.slab.T (0,C.X (0,ρ q)))
      ((T.phase σ).N (0,C.X (0,ρ q)) θ) (C.tangent (0,ρ q) 0) (C.tangent (0,ρ q) 1) 1 0 0 (-1)
    rw [one_smul,zero_smul,zero_smul,add_zero,zero_add,neg_one_smul] at hf
    refine hf.trans ?_
    change _ * C.capVolume o (ρ q) = _
    ring
  rw [t0,t1,hx,hv]
  exact neg_pos.mpr (hC _)

end FaceChart

/-- **The oriented projection basis.** If the graph labels of every projection basis are the inverse
of a diffeomorphism at time zero, then there is a basis for which each transported graph chart is
positive. -/
theorem exists_positive_basis (h : UniformDatum T Λ) (o : T.slab.Oriented) (σ : Sign) (θ : Sphere)
    (hg : ∀ a : AngularBasis θ, ∃ g : FaceLabels ≃ₘ[ℝ] Space, ∀ x,
      g.symm x = graphLabels T σ a x) :
    ∃ a : AngularBasis θ, ∀ C : FaceChart T σ θ,
      (∀ x, C.inverse (0,x) = graphLabels T σ a x) → C.Positive o := by
  let a := PhaseSlab.planeBasis θ
  obtain ⟨g,hg⟩ := hg a
  have h0 := zero_time T
  let C₀ : FaceChart T σ θ := .ofInitial h (h.isFlow σ θ) g fun q => by
    have he := congrArg Prod.fst (hg (g q))
    rw [g.symm_apply_apply] at he
    exact he.symm
  have hi (x : Space) : C₀.inverse (0,x) = graphLabels T σ a x := by
    change g.symm (h.back σ θ (0,x)) = _
    rw [h.back_zero]
    exact hg x
  rcases C₀.capVolume_sign o h with hp | hn
  · refine ⟨a,fun C hC => hp.congr fun q => ?_⟩
    have h₁ := C₀.slices.left 0 h0 (C.X (0,q))
    rw [hi,← hC,C.slices.right 0 h0] at h₁
    exact h₁.symm
  · refine ⟨reverseBasis a,fun C hC => FaceChart.positive_reverse hn fun q => ?_⟩
    have h₁ := C₀.slices.left 0 h0 (C.X (0,q))
    have h₂ : (q.1,planeReflection q.2) = C₀.inverse (0,C.X (0,q)) := by
      have h₃ := hC (C.X (0,q))
      rw [C.slices.right 0 h0,reverse_labels] at h₃
      refine (congrArg (fun q : FaceLabels => (q.1,planeReflection q.2)) h₃).trans ?_
      rw [hi]
      exact Prod.ext rfl (planeReflection_twice _)
    rw [h₂]
    exact h₁.symm

end Curvature.Strategy.Provisional
