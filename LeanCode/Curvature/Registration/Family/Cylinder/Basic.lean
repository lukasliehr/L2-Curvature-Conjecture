import Curvature.Registration.Family.Cylinder.Frame
import Curvature.Registration.Family.Geometry.Basic

/-!
# The comparison cylinder of a registered strip

For Definition 125.5(ii) (`st:fm188-1:family`), use the same height,
normal, clock and strip parameters as the embedding. The lapse has
both bounds on the full comparison cylinder, and the transported
adapted frame has zero shift in these global coordinates.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace FamilyGeometry
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

def capParameters (hs : F.C' * η ∈ Ioc (0:ℝ) 1) : SpatialCap.Parameters where
  η := F.C' * η
  Λ := F.Λ
  R₁ := F.R₁
  RU := F.RU
  RV := F.RV
  R₂ := F.R₂
  cb := F.cb
  ℓ := F.ℓ W.d
  size := hs
  one_le := F.one_le
  pos := F.R₁_pos
  inner := F.middle
  outer := F.outer
  margin := F.margin
  speed := F.cb_pos
  length := G.length
  remains := G.remains

end FamilyGeometry

namespace Family
variable {K v₀ η M : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    (B : SignedWitness true M η) {ψ : StripCap W B.R}
    (G : FamilyGeometry W F B.R ψ) (hs : F.C' * η ∈ Ioc (0:ℝ) 1)

private theorem smooth_restrict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Model → V} (h : Bel.ChartSmooth SpatialCap.slab f) (p : SpatialCap.Parameters) :
    Bel.ChartSmooth p.K f := by
  intro z hz
  obtain ⟨g,U,ho,hm,hg,he⟩ := h z (p.subset hz)
  exact ⟨g,U,ho,hm,hg,fun _ hy => he ⟨p.subset hy.1,hy.2⟩⟩

def cylinder : SpatialCap.Cylinder (G.capParameters hs) where
  g := B.R.coordMetric
  metric := fun _ hz => B.R.coordMetric_germ hz
  lorentz _ hz := ⟨_,B.R.coordFrame_ortho hz⟩
  future := B.R.coordT
  future_smooth := B.R.coordT_smooth
  future_timelike _ hz := (B.R.coordT_unit hz).trans_lt (by norm_num)
  n := B.R.n ∘ B.R.Y
  n_smooth := smooth_restrict B.R.coordN_smooth _
  lapse _ _ := ⟨B.bounds.lapse _,B.R.cartan.lapse_le _⟩
  frame := B.R.coordFrame
  orthonormal _ hz := B.R.coordFrame_ortho ((G.capParameters hs).subset hz)
  smooth i := smooth_restrict (B.R.coordFrame_smooth i) _
  normal z hz v := by
    have hh := (G.capParameters hs).subset hz
    rw [B.R.coordFrame_zero hh,B.R.coordT_pair hh]
    rfl
  oriented z hz := by
    have hh := (G.capParameters hs).subset hz
    rw [B.R.coordFrame_zero hh,B.R.coordT_unit hh]
    norm_num
  comparison := G.slice_comparison
  shift_bound z hz := by
    have hh := (G.capParameters hs).subset hz
    dsimp only [Function.comp_apply]
    rw [B.R.coordFrame_zero hh,← B.R.coord_velocity hh,sub_self,map_zero,Real.sqrt_zero]
    exact F.Λ_pos.le

variable {z : Model}

theorem frame_eq (hz : z ∈ SpatialCap.slab) (i : Fin 4) :
    (cylinder B G hs).e i z =
      (B.R.frame z.1 z.2).inverse (B.R.C.e i (B.R.Y z)) := B.R.coordFrame_eq hz i

theorem frame_push (hz : z ∈ SpatialCap.slab) (i : Fin 4) :
    B.R.frame z.1 z.2 ((cylinder B G hs).e i z) = B.R.C.e i (B.R.Y z) :=
  B.R.coordFrame_push hz i

theorem T_eq (hz : z ∈ SpatialCap.slab) :
    (cylinder B G hs).T z = B.R.coordT z := B.R.coordFrame_zero hz

theorem shift_zero (hz : z ∈ SpatialCap.slab) : (cylinder B G hs).β z = 0 := by
  rw [SpatialCap.Cylinder.β,T_eq B G hs hz]
  exact sub_eq_zero.mpr (B.R.coord_velocity hz)

def region : SpatialCap.Region (cylinder B G hs) where
  h := G.h
  W := G.regular.choose
  openW := G.regular.choose_spec.1
  contains := G.regular.choose_spec.2.1
  smooth := G.regular.choose_spec.2.2.1
  heights x hx := G.height (mem_closedBall_zero_iff.mp hx)
  slope := G.slope
  T₀ := G.T₀
  unit := G.unit
  normal := G.normal
  future x hx := by
    have hz := G.domain_sub (G.graph_mem ((mem_ball_zero_iff.mp hx).trans F.margin))
    rw [T_eq B G hs (z := (G.h x,x)) hz]
    exact G.future x hx
  tilt x hx := by
    have hz := G.domain_sub (G.graph_mem ((mem_ball_zero_iff.mp hx).trans F.margin))
    rw [T_eq B G hs (z := (G.h x,x)) hz]
    exact G.tilt x hx
  comparison := G.comparison

theorem region_eq : (region B G hs).Ω = G.Ω := by
  ext z
  constructor
  · intro h
    obtain ⟨ht,_,_⟩ := (region B G hs).cut_iff.mp
      (show z.2 ∈ (region B G hs).cut z.1 from h)
    exact ⟨ht.1,⟨h.1.2,ht.2⟩,h.2⟩
  · intro h
    exact (region B G hs).cut_iff.mpr ⟨⟨h.1,h.2.1.2⟩,
      mem_closedBall_zero_iff.mpr h.2.2,h.2.1.1⟩

end Family
end Curvature.Registration
