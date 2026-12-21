import Curvature.Geometry.Temporal.Interior.Identification

/-!
# Transport of interior derivatives to label components

For `st:fd010-1:normal-velocity`, the spatial Hessian coefficients depend
only on the local metric germ. Write out the along-map derivatives in
the ambient vector chart, including the Christoffel terms for the
moving tangent frame and for the normal.
-/

open Filter Set Manifold IsManifold
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal.Interior

open Harmonic (X)
open Chart (Form christoffel)
open NormalEvolution (time space hessian laplacian)
open AlongMap (part)
open RicciCoordinates (Mat)

theorem hessian_germ {G K : Model → Mat 3} {z : Model} (he : G =ᶠ[𝓝 z] K) (n : Model → ℝ) :
    hessian G n z = hessian K n z := by
  have hp (i j k : Fin 3) : part (space i) (fun y => G y j k) z =
      part (space i) (fun y => K y j k) z :=
    (AlongMap.part_germ (space i) (he.mono fun _ hy => congrArg (fun A : Mat 3 => A j k) hy)).eq_of_nhds
  simp only [hessian, NormalEvolution.connection, he.eq_of_nhds, hp]

theorem laplacian_germ {G K : Model → Mat 3} {z : Model} (he : G =ᶠ[𝓝 z] K) (n : Model → ℝ) :
    laplacian G n z = laplacian K n z := by
  rw [laplacian,laplacian,he.eq_of_nhds,hessian_germ he]

namespace Patch

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable {χ : OpenPartialHomeomorph N X} {a : M} {z : Model}
    {B : E → Form E} {O : Set Model} {P : Parametrization I g J t F}
    (R : Patch P χ a B O)

local notation "Y" => position I F χ a

include R

theorem e_diff (hz : z ∈ O) (i : Fin 3) : DifferentiableAt ℝ (P.e χ a i) z := by
  have hD : Parameter.OnBoxes O (P.e χ a i) := by
    intro K V hK hn hv hs
    have hu := P.labelD_regular R.atlas a K V hK hn hv (hs.trans R.chart)
    exact hu.clm_apply (hu.const (Sobolev.axis i))
  obtain ⟨K,V,hz',hk⟩ := NormalEvolution.box hD R.isOpen hz
  exact (hk.joint.contDiffAt
    ((isOpen_interior.prod hk.openSpace).mem_nhds hz')).differentiableAt (by simp)

theorem tangent_cov (hz : z ∈ O) (i : Fin 3) :
    AlongMap.D (smooth R.metric) (time 3) (NormalEvolution.tangent E Y i) z =
      part (time 3) (P.e χ a i) z +
        christoffel B (Y z) (P.n χ z • P.T χ a z) (P.e χ a i z) := by
  have he : (fun y => (NormalEvolution.tangent E Y i y : E)) =ᶠ[𝓝 z] P.e χ a i :=
    (R.isOpen.eventually_mem hz).mono fun _ hy => R.tangent hy i
  rw [D_model R.metric, AlongMap.coordinateD, R.speed hz,
    (AlongMap.part_germ _ he).eq_of_nhds, R.tangent hz]

theorem normal_cov (hz : z ∈ O) :
    AlongMap.D (smooth R.metric) (time 3) (vector Y (P.T χ a)) z =
      part (time 3) (P.T χ a) z +
        christoffel B (Y z) (P.n χ z • P.T χ a z) (P.T χ a z) := by
  rw [D_model R.metric,AlongMap.coordinateD,R.speed hz]

theorem normal_spatial_cov (hz : z ∈ O) (i : Fin 3) :
    AlongMap.D (smooth R.metric) (space i) (vector Y (P.T χ a)) z =
      part (space i) (P.T χ a) z +
        christoffel B (Y z) (P.e χ a i z) (P.T χ a z) := by
  rw [D_model R.metric,AlongMap.coordinateD,R.part_e hz]

theorem metric_germ [IsManifold I ∞ M] (hz : z ∈ O) :
    NormalEvolution.metric (field B) Y =ᶠ[𝓝 z] P.G χ :=
  (R.isOpen.eventually_mem hz).mono fun _ hy => R.metric_eq hy

variable [IsManifold I ∞ M] [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] (h : Space I g J t)
include h

theorem second_germ (hz : z ∈ O) :
    NormalEvolution.second (smooth R.metric) (vector Y (P.T χ a)) =ᶠ[𝓝 z] P.K h χ :=
  (R.isOpen.eventually_mem hz).mono fun _ hy => R.second_eq h hy

end Patch
end Curvature.Temporal.Interior
