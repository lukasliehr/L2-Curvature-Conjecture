import Curvature.Coulomb.Initial.LeafCurvature
import Curvature.Coulomb.Initial.LeafIdentities

/-!
# The spacetime curvature of a closed slab

For `st:fd038-2:geometry`. The values of the curvature at a point of the closed slab are given by
Gauss on tangent vectors, by Codazzi with one normal and by `E = Ric(g) - k²` with two normals. The
symmetries of the curvature reduce every ordered component in an adapted frame to these three
blocks, so one bound for the blocks bounds the whole array.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Initial

open Harmonic (X)
open Chart (Form IsMetricOn christoffel curvatureOp curvatureValue ricci)
open Connection.Temporal (shape shapeTrace)
open NormalFoliation (slice square)
open Optical
open Optical.NormalData (Event)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Reduction

variable {R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {M : ℝ}

/-- A tensor with the symmetries of the curvature is bounded by its three blocks. -/
theorem components_le (h₁ : ∀ μ ν α β, R μ ν α β = -R ν μ α β)
    (h₂ : ∀ μ ν α β, R μ ν α β = -R μ ν β α) (h₃ : ∀ μ ν α β, R μ ν α β = R α β μ ν)
    (hs : ∀ i j a b : Fin 3, |R i.succ j.succ a.succ b.succ| ≤ M)
    (hc : ∀ i j a : Fin 3, |R i.succ j.succ a.succ 0| ≤ M)
    (he : ∀ i j : Fin 3, |R 0 i.succ 0 j.succ| ≤ M) (μ ν α β : Fin 4) : |R μ ν α β| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (he 0 0)
  have z₁ (μ α β) : |R μ μ α β| ≤ M := by
    rw [show R μ μ α β = 0 by linarith [h₁ μ μ α β],abs_zero]
    exact hM
  have z₂ (μ ν α) : |R μ ν α α| ≤ M := by
    rw [show R μ ν α α = 0 by linarith [h₂ μ ν α α],abs_zero]
    exact hM
  have s₁ {μ ν α β} (h : |R ν μ α β| ≤ M) : |R μ ν α β| ≤ M := by rwa [h₁,abs_neg]
  have s₂ {μ ν α β} (h : |R μ ν β α| ≤ M) : |R μ ν α β| ≤ M := by rwa [h₂,abs_neg]
  have s₃ {μ ν α β} (h : |R α β μ ν| ≤ M) : |R μ ν α β| ≤ M := by rwa [h₃]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
    refine Fin.cases ?_ (fun a => ?_) α <;> refine Fin.cases ?_ (fun b => ?_) β
  · exact z₁ _ _ _
  · exact z₁ _ _ _
  · exact z₁ _ _ _
  · exact z₁ _ _ _
  · exact z₂ _ _ _
  · exact he j b
  · exact s₂ (he j a)
  · exact s₃ (s₂ (hc a b j))
  · exact z₂ _ _ _
  · exact s₁ (he i b)
  · exact s₁ (s₂ (he i a))
  · exact s₃ (hc a b i)
  · exact z₂ _ _ _
  · exact s₂ (hc i j b)
  · exact hc i j a
  · exact hs i j a b

end Reduction

variable {J : Time.Domain} {P : SlabMetric J} {w : Event}

/-- The value `R(u,v,z,y) = 𝐠(R(u,v)y,z)` of the curvature of the slab. -/
def slabValue (P : SlabMetric J) (w u v z y : Event) : ℝ :=
  P.metric w (SlabMetric.curvature P w u v y) z

namespace LocalBlock

variable {U : Set Event} {n : Event → ℝ} {h : Event → Form X} (B : LocalBlock P U n h)
include B

theorem value_eq (hw : w ∈ P.slab ∩ U) (u v z y : Event) :
    slabValue P w u v z y = curvatureValue (blockMetric n h) w u v z y := by
  rw [slabValue,curvatureValue,(B.germ hw.2).curvature_eq hw,(B.germ hw.2).agrees hw]

/-- The value in the coordinates of the hypersurface. -/
theorem hypersurface_value (u v z y : Event) :
    curvatureValue (B.block.hypersurface w.1).g ((B.block.hypersurface w.1).L w.2) u v z y =
      curvatureValue (blockMetric n h) w u v z y := by
  have ht : NormalFoliation.spaceL X w.2 + (w.1,0) = w := by
    refine Prod.ext ?_ ?_ <;> simp [NormalFoliation.space]
  change (fun x => blockMetric n h (x + (w.1,0))) (NormalFoliation.spaceL X w.2)
    (curvatureOp (christoffel fun x => blockMetric n h (x + (w.1,0)))
      (NormalFoliation.spaceL X w.2) u v y) z = _
  rw [Chart.curvatureOp_translate]
  change blockMetric n h (NormalFoliation.spaceL X w.2 + (w.1,0)) _ z = _
  rw [ht]
  rfl

end LocalBlock

section Values

variable (hw : w ∈ P.slab)
include hw

/-- Gauss: `R(u,v,z,y) = Riem(g)(u,v,z,y) + k(u,z)k(v,y) - k(u,y)k(v,z)`. -/
theorem slab_gauss (u v z y : X) : slabValue P w (0,u) (0,v) (0,z) (0,y) =
    curvatureValue (slice P.h w.1) w.2 u v z y +
      (shape P w u z * shape P w v y - shape P w u y * shape P w v z) := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hg := (B.block.hypersurface w.1).gauss (x := w.2) hU u v z y
  rw [B.hypersurface_value,B.block.hypersurface_b hU,B.second_eq hz] at hg
  have hs : curvatureValue (B.block.hypersurface w.1).h w.2 u v z y =
      curvatureValue (slice P.h w.1) w.2 u v z y := by
    have hn := B.slice_near B.spatial hz
    change slice h w.1 w.2 (curvatureOp (christoffel (slice h w.1)) w.2 u v y) z = _
    rw [curvatureOp_near hn,hn.eq_of_nhds]
    rfl
  have h₄ : (B.block.hypersurface w.1).ε = -1 := rfl
  rw [hs,h₄] at hg
  rw [B.value_eq hz]
  refine Eq.trans hg ?_
  ring

/-- Codazzi: `R(u,v,z,T) = (∇_v k)(u,z) - (∇_u k)(v,z)`. -/
theorem slab_codazzi (u v z : X) : slabValue P w (0,u) (0,v) (0,z) (P.T w) =
    secondDerivative P w v u z - secondDerivative P w u v z := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hg := (B.block.hypersurface w.1).codazzi (x := w.2) hU u v z
  have h₄ : (B.block.hypersurface w.1).ε = -1 := rfl
  rw [B.hypersurface_value,B.db_eq hz,B.db_eq hz,h₄] at hg
  rw [B.value_eq hz,← B.normal_eq hz]
  refine Eq.trans hg ?_
  ring

/-- With two normals `R(T,u,T,v) = Ric(g)(u,v) - k²(u,v)` in a maximal vacuum. -/
theorem slab_electric (hv : P.lorentzian.toSmoothMetric.Vacuum)
    (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) (u v : X) :
    slabValue P w (P.T w) (0,u) (P.T w) (0,v) =
      ricci (slice P.h w.1) w.2 u v - square P.h (shape P) w u v := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  have hR : ricci (slice h w.1) w.2 = ricci (slice P.h w.1) w.2 :=
    ricci_near (B.slice_near B.spatial hz)
  have he := B.block.electric_vacuum hU (B.ricci_zero hv hz) u v
  rw [(B.mean_derivative hm hz).1,hR,NormalFoliation.square_apply,NormalFoliation.shape,
    B.spatial hz,B.second_eq hz] at he
  rw [B.value_eq hz,← B.normal_eq hz]
  refine Eq.trans he ?_
  rw [NormalFoliation.square_apply,NormalFoliation.shape]
  ring

theorem slabValue_symmetries (u v z y : Event) :
    slabValue P w u v z y = -slabValue P w v u z y ∧
    slabValue P w u v z y = -slabValue P w u v y z ∧
    slabValue P w u v z y = slabValue P w z y u v := by
  obtain ⟨U,n,h,B,hU⟩ := exists_localBlock hw
  have hz : w ∈ P.slab ∩ U := ⟨hw,hU⟩
  simp only [B.value_eq hz]
  exact ⟨Chart.curvatureValue_swap_first _ _ _ _ _ _,
    Chart.IsMetricOn.curvatureValue_swap_last B.block.ambient hU _ _ _ _,
    B.block.ambient.pair_symmetry hU _ _ _ _⟩

end Values

end Curvature.Coulomb.Initial
