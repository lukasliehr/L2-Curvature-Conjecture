import Curvature.WaveAtlas.Forms
import Curvature.Geometry.NormalFoliation.Connection

/-!
# Comparing product coordinates and wave coordinates

The chart computation in `st:fd203-3:compare` takes place on an
arbitrary open neighborhood of a point. Clock preservation fixes
the time component of every tangent vector and forces the time
component of the second derivative of the map to vanish.
-/

open Filter Module Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Real Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Compare
open Sobolev (axis)
open Weighted (X)
open Einstein (metric point spacePart Sym)
open Einstein.CanonicalData (sliceIn spatialOut)
open NormalFoliation (Block space time)
open Forms (K₂ C₂)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L J : ℝ} {U : Set (ℝ × E)} {n : ℝ × E → ℝ} {H : ℝ × E → Chart.Form E}
    {g : ℝ × E → Chart.Form (ℝ × E)} {z : ℝ × E}

structure Coordinates (L J : ℝ) (g : ℝ × E → Chart.Form (ℝ × E)) (z : ℝ × E) where
  D : Set (ℝ × E)
  O : Set Einstein.X
  G : Einstein.X → Sym 4
  F : ℝ × E → Einstein.X
  mem : z ∈ D
  wave : Forms.Setting L J O G
  iso : Chart.MetricPullbackOn F g (metric G) D D O
  clock : ∀ y ∈ D, F y 0 = y.1

namespace Coordinates
variable (A : Coordinates L J g z)

omit [FiniteDimensional ℝ E] in
theorem maps : A.F z ∈ A.O := A.iso.mapsTo A.mem

omit [FiniteDimensional ℝ E] in
theorem differential {y : ℝ × E} (hy : y ∈ A.D) (u : ℝ × E) :
    fderiv ℝ A.F y u 0 = u.1 := by
  let L₀ := EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)
  have he : L₀ ∘ A.F =ᶠ[𝓝 y] Prod.fst := (A.iso.source.isOpen.eventually_mem hy).mono A.clock
  have hh := L₀.hasFDerivAt.comp y ((A.iso.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hd := hh.fderiv
  rw [he.fderiv_eq,hasFDerivAt_fst.fderiv] at hd
  exact DFunLike.congr_fun hd.symm u

omit [FiniteDimensional ℝ E] in
theorem second (u v : ℝ × E) : fderiv ℝ (fderiv ℝ A.F) z u v 0 = 0 := by
  let L₀ := EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)
  have he : L₀ ∘ (fun y => fderiv ℝ A.F y v) =ᶠ[𝓝 z] fun _ => v.1 :=
    (A.iso.source.isOpen.eventually_mem A.mem).mono fun _ hy => A.differential hy v
  have hh := L₀.hasFDerivAt.comp z (Chart.hasFDerivAt_eval
    ((A.iso.contDiffAt_fderiv A.mem).differentiableAt (by simp)).hasFDerivAt v)
  have hd := hh.fderiv
  rw [he.fderiv_eq,fderiv_fun_const] at hd
  exact DFunLike.congr_fun hd.symm u

def spatial : E →L[ℝ] X :=
  spatialOut.comp ((fderiv ℝ A.F z).comp (NormalFoliation.spaceL E))

omit [FiniteDimensional ℝ E] in
theorem spatial_apply (v : E) :
    sliceIn (A.spatial v) = fderiv ℝ A.F z (space v) := by
  let w := fderiv ℝ A.F z (space v)
  have ht : w 0 = 0 := A.differential A.mem (space v)
  change point 0 (spacePart w) = w
  rw [← ht,Einstein.point_spacePart]

theorem spatial_bijective : Function.Bijective A.spatial := by
  constructor
  · intro u v he
    have hh := congrArg sliceIn he
    rw [A.spatial_apply,A.spatial_apply] at hh
    exact congrArg Prod.snd (A.iso.injective A.mem hh)
  · intro v
    obtain ⟨w,hw⟩ := A.iso.surjective A.mem (sliceIn v)
    have ht := A.differential A.mem w
    rw [hw,Einstein.CanonicalData.sliceIn_apply,Einstein.point_time] at ht
    refine ⟨w.2,Einstein.CanonicalData.slice_injective ?_⟩
    rw [A.spatial_apply,show space w.2 = w from Prod.ext ht rfl,hw]

def equiv : E ≃ₗ[ℝ] X := LinearEquiv.ofBijective A.spatial.toLinearMap A.spatial_bijective

variable (B : Block U n H g) (hz : z ∈ U)
include A B hz

theorem time_vector :
    fderiv ℝ A.F z (time E) =
      -(n z)^2 • Einstein.NormalFlow.gradient A.G (A.F z) := by
  apply (A.wave.metric_on.invertible _ A.maps).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := A.iso.surjective A.mem w
  rw [← A.iso.metric z A.mem,B.block z hz,map_smul,smul_apply,smul_eq_mul,
    A.wave.gradient_pair A.maps,A.differential A.mem]
  simp [time]

theorem lapse_eq : n z = Einstein.NormalFlow.lapse A.G (A.F z) := by
  have ht := A.differential A.mem (time E)
  rw [A.time_vector B hz,PiLp.smul_apply,smul_eq_mul,Einstein.NormalFlow.gradient_entry] at ht
  have hn := neg_pos.mpr (A.wave.negative A.maps)
  apply (sq_eq_sq₀ (B.positive _ hz).le (A.wave.lapse_pos A.maps).le).mp
  rw [Einstein.NormalFlow.lapse,inv_pow,Real.sq_sqrt hn.le]
  exact eq_inv_of_mul_eq_one_left (by rw [mul_neg,← neg_mul]; exact ht)

omit [FiniteDimensional ℝ E] in
theorem first_form (u v : E) :
    H z u v = Forms.h A.G (A.F z) (A.spatial u) (A.spatial v) := by
  rw [Forms.h_apply,A.spatial_apply,A.spatial_apply,← A.iso.metric z A.mem,B.space_space hz]

theorem second_form (u v : E) :
    NormalFoliation.k n g z u v = Forms.k A.G (A.F z) (A.spatial u) (A.spatial v) := by
  have ht := A.differential A.mem (Chart.christoffel g z (space u) (space v))
  rw [A.iso.christoffel_map A.mem,PiLp.add_apply,A.second,zero_add,
    B.gamma_space_space hz] at ht
  rw [A.wave.k_eq A.maps,A.spatial_apply,A.spatial_apply,ht,← A.lapse_eq B hz]
  simp only [Prod.fst_sub,Prod.smul_fst,NormalFoliation.normal,space,time,smul_eq_mul,
    mul_one,zero_sub]
  have hn := (B.positive _ hz).ne'
  field_simp

theorem lapse_bounds : L⁻¹ ≤ n z ∧ n z ≤ L := by
  rw [A.lapse_eq B hz]
  exact A.wave.lapse_bounds A.maps

theorem quadratic (v : E) :
    |NormalFoliation.k n g z v v| ≤ K₂ L J * H z v v := by
  rw [A.first_form B hz,A.second_form B hz]
  exact A.wave.quadratic A.maps _

end Coordinates
end Curvature.WaveAtlas.Compare
