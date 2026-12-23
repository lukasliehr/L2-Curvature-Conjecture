import Curvature.Optical.Bootstrap.Sharp
import Curvature.Strategy.Provisional.Bootstrap.Transfer
import Curvature.Strategy.Provisional.Sharp

/-!
# The decompositions of the sharp theorem in the planar setting

For `st:fd152-4:bootstrap`. On a face of the sharp prefix the parallel frame, the section metric and
the time connection are those of every planar setting in the graph labels. The two Borel
decompositions of `st:a16-sharp:main` for `χ` and `ζ` therefore are the splittings of
`st:fd152-2:sharp-bounds`, with the same energy and block norms.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Optical
open Optical.Bootstrap (SmallFace)
open Optical.Bootstrap.SharpEstimate (Agreement physical)
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField basis)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- A multiple of a screen field in the planar labels. -/
theorem FaceChart.planeField_smul {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere}
    (C : FaceChart T σ θ) (c : ℝ) {k : ℕ} (n : Event → ℝ) (F : SlotField k) (z : ℝ × R₂) :
    C.planeField c (fun q => n q • F q) z = n (C.face c z) • C.planeField c F z := by
  apply (Tensor.components basis 0 k).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  rw [map_smul,Pi.smul_apply,C.planeField_components,C.planeField_components]
  rfl

/-- The covariant derivative on a slice only depends on the metric and the field. -/
theorem slice_gradient_congr {k : ℕ} {g g' : BilinearField 𝓘(ℝ,R₂) R₂}
    (hg : IsRiemannian 𝓘(ℝ,R₂) g) (hg' : IsRiemannian 𝓘(ℝ,R₂) g') (h : g = g')
    {U U' : R₂ → Tensor R₂ 0 k} (hU : U = U') (y : R₂) :
    (Tensor.covariantDerivative basis hg.toSmoothMetric (fun y => U y) y : Tensor R₂ 0 (k+1)) =
      Tensor.covariantDerivative basis hg'.toSmoothMetric (fun y => U' y) y := by
  subst h hU
  rfl

namespace PrefixLabels.SharpInputs

variable {S Λ D d : ℝ} {G : Geometry S d} {h : UniformDatum G.transported Λ}
  {o : G.transported.slab.Oriented} {L : PrefixLabels h o} {p : Profiles}
  {C C_o C_ℓ a m η r K K' : ℝ} (I : L.SharpInputs p D C C_o C_ℓ a m η r) (hK : 1 ≤ K)
  (F : Sharp.Cutoff) (hη : 0 < η)
  (hl : r + η ≤ Optical.Bootstrap.threshold (sharpCost Λ D K C C_o C_ℓ))
  (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The selected face of the sharp prefix with sign σ, angle θ and level c. -/
def face : SmallFace F p (sharpCost Λ D K C C_o C_ℓ) r η S :=
  Optical.Bootstrap.SharpEstimate.select (I.sharpPrefix hK F) G.length hη σ θ c hl

variable (Q : (L.graphChart σ θ).PlanarSetting c K')

theorem face_frame {t : ℝ} (ht : t ∈ Icc 0 S) (y : R₂) :
    (I.face hK F hη hl σ θ c).setting.e t y = Q.A.e t y :=
  I.selection_frame hK σ θ c F hη Q ht y

/-- The planar geometry of the selected face and the one of the planar setting agree. -/
theorem face_agrees : (I.face hK F hη hl σ θ c).planar.Agrees Q.A where
  metric t ht := by
    funext y
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h₁ := (I.face hK F hη hl σ θ c).metric (t,y) ⟨ht,mem_univ _⟩
    refine (congrArg (fun B : R₂ →L[ℝ] R₂ →L[ℝ] ℝ => B v w) h₁).trans ?_
    exact (L.branch_metric I.comparison σ θ c (z := (t,y)) ⟨ht,mem_univ _⟩ v w).trans
      (Q.metric t ht y v w).symm
  frame t ht y := I.face_frame hK F hη hl σ θ c Q ht y
  connection z hz := (Q.connection_eq I.comparison (z := z) hz).symm

variable {k : ℕ} {U : SlabField 0 k} {f : SlotField k} {B : ℝ}
  {P E : ℝ × R₂ → Sobolev.Gradient 2 (Sharp.Frame.ListSpace (0+k))}

/-- The section gradient of `nf` in the setting of the selected face and in the planar setting. -/
theorem face_gradient (hU : Sharp.Frame.Smooth S U)
    (he : ∀ z ∈ ClosedData.cylinder 0 S R₂, U z = (L.graphChart σ θ).planeField c f z)
    {z : ℝ × R₂} (hz : z ∈ ClosedData.cylinder 0 S R₂) :
    physical (I.face hK F hη hl σ θ c) (Optical.Bootstrap.Resolvent.gradient
      (I.face hK F hη hl σ θ c) ((I.face hK F hη hl σ θ c).setting.list U)) z =
      Q.gradient ((L.graphChart σ θ).planeField c fun q => G.transported.slab.n q • f q) z := by
  refine (Optical.Bootstrap.SharpEstimate.physical_gradient (I.face hK F hη hl σ θ c) hU
    (z := z) hz).trans ?_
  refine slice_gradient_congr ((I.face hK F hη hl σ θ c).setting.γ_metric hz.1)
    (Q.A.P z.1).riemannian ?_ (funext fun y => ?_) z.2
  · funext y
    have h₁ := (I.face hK F hη hl σ θ c).metric (z.1,y) ⟨hz.1,mem_univ _⟩
    exact h₁.symm.trans (congrFun ((I.face_agrees hK F hη hl σ θ c Q).metric z.1 hz.1) y)
  · have h₁ : (z.1,y) ∈ ClosedData.cylinder 0 S R₂ := ⟨hz.1,mem_univ _⟩
    exact (congrArg (fun V => (I.face hK F hη hl σ θ c).setting.n (z.1,y) • V)
      (he _ h₁)).trans ((L.graphChart σ θ).planeField_smul c G.transported.slab.n f (z.1,y)).symm

/-- A decomposition of the sharp theorem is a splitting in every planar setting of the face. -/
theorem face_splitting (hU : Sharp.Frame.Smooth S U)
    (he : ∀ z ∈ ClosedData.cylinder 0 S R₂, U z = (L.graphChart σ θ).planeField c f z)
    (H : Agreement (I.face hK F hη hl σ θ c) ((I.face hK F hη hl σ θ c).setting.list U) P E)
    (hb : Optical.Bootstrap.Joint.sizeOnFace (I.face hK F hη hl σ θ c) P E ≤ ENNReal.ofReal B) :
    Q.Splitting p f B (physical (I.face hK F hη hl σ θ c) P)
      (physical (I.face hK F hη hl σ θ c) E) := by
  let A := I.face hK F hη hl σ θ c
  have ha : A.planar.Agrees Q.A := I.face_agrees hK F hη hl σ θ c Q
  have hm {V : SlabField 0 (k+1)}
      (hV : StronglyMeasurable fun z => Sharp.Frame.components basis 0 (k+1) (V z)) (ij) :
      Measurable fun z => Tensor.components basis 0 (k+1) (V z) ij := by
    have h₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.append ij.1 ij.2)).continuous.measurable).comp
      hV.measurable
    have h₂ : (fun z => Tensor.components basis 0 (k+1) (V z) ij) = fun z =>
        Sharp.Frame.components basis 0 (k+1) (V z) (Fin.append ij.1 ij.2) :=
      funext fun z => (Sharp.Frame.components_append _ _ _ _ _ _).symm
    rw [h₂]
    exact h₁
  refine ⟨hm H.primitive_coordinates,hm H.error_coordinates,?_,?_⟩
  · have h₁ := A.planar.weak_time_entries H.equation
    refine h₁.congr ?_ ?_
    · exact (ae_restrict_mem (Sharp.openSlab S).isOpen.measurableSet).mono fun z hz =>
        ha.entries_eq _ (Planar.open_subset hz)
    · refine (ae_restrict_mem (Sharp.openSlab S).isOpen.measurableSet).mono fun z hz => ?_
      have hz' := Planar.open_subset hz
      refine (ha.entries_eq _ hz').trans ?_
      refine congrArg (Sharp.Frame.components (Q.A.e z.1 z.2) 0 (k+1)) ?_
      exact congrArg (fun V => V - physical A E z)
        (I.face_gradient hK F hη hl σ θ c Q hU he hz')
  · refine le_trans (le_of_eq ?_) hb
    have h₁ : Q.energy (physical A P) =
        Optical.Bootstrap.Resolvent.gradientEnergy A P := (ha.energy_eq _).symm.trans H.energy
    have h₂ := (ha.blocks_eq A.coordinates.density Q.coordinates.density p
      (physical A E)).symm.trans H.heat
    exact congrArg₂ (· + ·) h₁ h₂

end PrefixLabels.SharpInputs
end Curvature.Strategy.Provisional
