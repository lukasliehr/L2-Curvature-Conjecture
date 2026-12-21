import Curvature.Registration.WaveHit.Patch

/-!
# The open comparison and its continuous inverse

For `st:fd217-1:wave-hit`, reserve the outer half-unit of spatial
radius. Both segments stay in this smaller chart. Continuity of the
comparison up to the zero face follows by compactness of the closed
strip of radius 5/2 and injectivity of the chart on it.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit.Patch

open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open Sobolev (axis)

local notation "A" => 𝓘(ℝ,Target)

variable {E E' H H' M M' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {g : BilinearField I M} {g' : BilinearField I' M'} {t : M → ℝ} {t' : M' → ℝ}
    {ι : N → M} {ι' : N → M'} {F : ℝ × N → M} {F' : ℝ × N → M'}
    {a b s : ℝ} {x : N} {G : Target → Chart.Form Target} {χ : OpenPartialHomeomorph N X}
    (P : Patch I g t ι F G χ b) (Q : Patch I' g' t' ι' F' G χ b)

theorem spatial_D {u : ℝ} (hu : u ∈ Icc 0 b) {z : X} (hz : z ∈ ball (0:X) 3) :
    spatial P.Y (P.D (u,z)) = z := by
  rw [spatial,P.value u hu z hz,Einstein.spacePart_point]

theorem time_eq {p : M} (hp : p ∈ P.W) : P.Y p 0 = P.f (t p) (spatial P.Y p) := by
  obtain ⟨ht,hz,he⟩ := P.coordinates p hp
  have hh := P.value _ ht _ hz
  rw [he] at hh
  exact congrArg (fun w : Target => w 0) hh

theorem time_upper {p : M} (hp : p ∈ P.W) : P.Y p 0 ≤ 0 := by
  obtain ⟨ht,hz,_⟩ := P.coordinates p hp
  obtain ⟨_,hm,he,_⟩ := P.height _ hz
  rw [P.time_eq hp,← he]
  exact hm.antitoneOn (left_mem_Icc.mpr P.pos.le) ht ht.1

theorem time_lower {p : M} (hp : p ∈ P.W) (ht : t p < b) :
    P.f b (spatial P.Y p) < P.Y p 0 := by
  obtain ⟨h,hz,_⟩ := P.coordinates p hp
  rw [P.time_eq hp]
  exact (P.height _ hz).2.1 h (right_mem_Icc.mpr P.pos.le) ht

def core : Set M := P.D '' (Icc 0 b ×ˢ closedBall (0:X) (5/2))

theorem core_compact : IsCompact P.core :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (P.continuous.mono (Set.prod_mono Subset.rfl (closedBall_subset_ball (by norm_num))))

theorem core_subset : P.core ⊆ P.W := by
  rintro _ ⟨z,hz,rfl⟩
  exact P.section_mem _ hz.1 _ (closedBall_subset_ball (by norm_num) hz.2)

theorem core_mem {p : M} (hp : p ∈ P.W) (hz : ‖spatial P.Y p‖ < 5/2) : p ∈ P.core :=
  ⟨(t p,spatial P.Y p),⟨(P.coordinates _ hp).1,mem_closedBall_zero_iff.mpr hz.le⟩,
    (P.coordinates _ hp).2.2⟩

def overlap : Set M := {p | p ∈ P.W ∧ t p < b ∧ ‖spatial P.Y p‖ < 5/2 ∧
  Q.f b (spatial P.Y p) < P.Y p 0}

theorem overlap_open : IsOpen (P.overlap Q) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨hp,ht,hz,he⟩
  have hc := (spatial_smooth P.smooth).continuous
  have hh := ((Q.slope b (right_mem_Icc.mpr Q.pos.le)).1.continuousOn.continuousAt
    (isOpen_ball.mem_nhds (P.coordinates p hp).2.1)).comp (hc.continuousAt (x := p))
  have hy : Continuous (fun p => P.Y p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous.comp P.smooth.continuous
  exact inter_mem (P.openSet.mem_nhds hp) (inter_mem (P.time.continuousAt.eventually
    (gt_mem_nhds ht)) (inter_mem (hc.norm.continuousAt.eventually
    (gt_mem_nhds hz)) (hh.eventually_lt hy.continuousAt he)))

theorem exists_point {y : Target} (hy : ‖spacePart y‖ < 5/2) (hl : P.f b (spacePart y) < y 0)
    (hu : y 0 ≤ 0) :
    ∃ p ∈ P.W, P.Y p = y ∧ t p < b := by
  have hz : spacePart y ∈ ball (0:X) 3 := mem_ball_zero_iff.mpr (hy.trans (by norm_num))
  obtain ⟨hc,_,he,_⟩ := P.height _ hz
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' P.pos.le hc
    (show y 0 ∈ Icc (P.f b (spacePart y)) (P.f 0 (spacePart y)) by rw [he]; exact ⟨hl.le,hu⟩)
  change P.f s (spacePart y) = y 0 at hs'
  refine ⟨_,P.section_mem _ hs _ hz,?_,?_⟩
  · rw [P.value _ hs _ hz,hs',Einstein.point_spacePart]
  · rw [P.clock _ hs _ hz]
    exact lt_of_le_of_ne hs.2 (fun h => hl.ne (h ▸ hs'))

def send (p : M) : M' :=
  letI : Nonempty M' := ⟨Q.D (0,0)⟩
  Function.invFunOn Q.Y Q.W (P.Y p)

theorem send_spec {p : M} (hp : p ∈ P.overlap Q) :
    P.send Q p ∈ Q.overlap P ∧ Q.Y (P.send Q p) = P.Y p := by
  letI : Nonempty M' := ⟨Q.D (0,0)⟩
  obtain ⟨q,hq,he,ht⟩ := Q.exists_point (y := P.Y p) hp.2.2.1 hp.2.2.2 (P.time_upper hp.1)
  have heq : P.send Q p = q := by
    unfold send
    rw [← he]
    exact Q.inj.leftInvOn_invFunOn hq
  rw [heq]
  refine ⟨⟨hq,ht,?_,?_⟩,he⟩
  · rw [spatial,he]
    exact hp.2.2.1
  · rw [spatial,he]
    exact P.time_lower hp.1 hp.2.1

theorem send_continuous : ContinuousOn (P.send Q) (P.overlap Q) := by
  intro p hp
  obtain ⟨hq,he⟩ := P.send_spec Q hp
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨V,hV,ho,hq'⟩ := mem_nhds_iff.mp hU
  have hc := (Q.core_compact.inter_right ho.isClosed_compl).image Q.smooth.continuous
  have hm : P.Y p ∈ (Q.Y '' (Q.core ∩ Vᶜ))ᶜ := by
    rintro ⟨q,hq₁,hq₂⟩
    exact hq₁.2 ((Q.inj (Q.core_subset hq₁.1) hq.1 (hq₂.trans he.symm)).symm ▸ hq')
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (P.smooth.continuous.continuousAt.preimage_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hm))]
    with z hz hz'
  obtain ⟨hq₀,hzq⟩ := P.send_spec Q hz
  apply hV
  by_contra hn
  exact hz' ⟨P.send Q z,⟨Q.core_mem hq₀.1 hq₀.2.2.1,hn⟩,hzq⟩

theorem send_inverse {p : M} (hp : p ∈ P.overlap Q) : Q.send P (P.send Q p) = p := by
  obtain ⟨hq,he⟩ := P.send_spec Q hp
  obtain ⟨hp',he'⟩ := Q.send_spec P hq
  exact P.inj hp'.1 hp.1 (he'.trans he)

def transition : OpenPartialHomeomorph M M' where
  source := P.overlap Q
  target := Q.overlap P
  toFun := P.send Q
  invFun := Q.send P
  map_source' _ hp := (P.send_spec Q hp).1
  map_target' _ hq := (Q.send_spec P hq).1
  left_inv' _ hp := P.send_inverse Q hp
  right_inv' _ hq := Q.send_inverse P hq
  open_source := P.overlap_open Q
  open_target := Q.overlap_open P
  continuousOn_toFun := P.send_continuous Q
  continuousOn_invFun := Q.send_continuous P

end Curvature.Registration.WaveHit.Patch
