import Curvature.Registration.WaveHit.Slab

/-!
# The wave height on the closed slab

For `st:fd217-1:wave-hit`, the identity of the time coordinate gives
a continuous inverse through the faces, while the derivative estimate
only needs the open strip. Here time increases toward the terminal cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open SmallGraph (cylinder)
open Temporal (Leaf inclusion)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Target)
local notation "B" => 𝓘(ℝ,Temporal.Model)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {h : Physical I g J t F 0 b γ} {G : Target → Chart.Form Target}
    {χ : OpenPartialHomeomorph N X}

namespace SlabChart
variable (U : SlabChart h G a χ)

theorem denominator {p : M} (hp : p ∈ U.W) :
    1/2 < -G (U.Y p) (pushedNormal I g t U.Y p) (axis 0) := by
  have hm := U.into hp
  have hm' : point 0 (spacePart (U.Y p)) ∈ cylinder a 6 :=
    ⟨by simpa using (abs_nonneg _).trans_lt hm.1,by simpa using hm.2⟩
  exact SmallGraph.Bounds.denominator (U.model.norm _ hm) (U.model.row _ hm' rfl)
    (U.model.close _ hm) (U.normal_bound hp)

theorem future {p : M} (hp : p ∈ U.W) (v : TangentSpace I p) :
    Timelike g v ∧ 0 < mvfderiv I t p v ↔
      G (U.Y p) (mvfderiv I U.Y p v) (mvfderiv I U.Y p v) < 0 ∧
      G (U.Y p) (axis 0) (mvfderiv I U.Y p v) < 0 := by
  obtain ⟨w,hw⟩ := (U.inv p hp).surjective (axis 0)
  have ht : Timelike g w := by
    rw [Timelike,U.metric _ hp,hw]
    exact U.model.axis _ (U.into hp)
  have hv : 0 < mvfderiv I t p w := by
    rw [h.clock_normal,U.metric _ hp,hw]
    exact div_pos (lt_trans (by norm_num) (U.denominator hp)) (h.space.slab.lapse_pos p)
  rw [← hw,← U.metric _ hp,← U.metric _ hp,h.space.slab.metric.symm p w v]
  exact and_congr_right fun h' => (h.space.slab.timelike_pair_iff ht hv h').symm

theorem registration :
    R1 I g t U.Y G (fun _ => axis 0) (cylinder a 6) U.W :=
  ⟨U.isOpen,fun p hp => ⟨U.into hp,U.inv p hp,U.metric p hp,fun v => (U.future hp v).mp⟩⟩

include U in
theorem futureAxis : FutureAxis G (fun _ => axis 0) (cylinder a 6) :=
  fun y hy => ⟨U.model.axis y hy,U.model.axis y hy⟩

theorem D_continuous : ContinuousOn U.D (strip b) := by
  intro z hz
  obtain ⟨hp,he⟩ := U.D_spec hz
  obtain ⟨c,hc⟩ := h.clock_inverse U.slab (spatial_extensions U.ext)
    (h.coordinates_invertible U.smooth U.futureAxis (U.registration.atPoint _ hp))
  have hv : c.e (U.D z) = z := (congrFun hc _).trans he
  have hm : z ∈ c.e.target := (congrArg (fun y => y ∈ c.e.target) hv).mp (c.e.map_source c.mem)
  have ht : Tendsto id (𝓝[strip b] z) (𝓝[c.e.target] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,?_⟩
    rw [c.target] at hm ⊢
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (c.isOpen.mem_nhds hm.1)] with y hy hy'
    exact ⟨hy',h.interval.ge hy.1,mem_univ _⟩
  have hd : Tendsto c.e.symm (𝓝[strip b] z) (𝓝 (U.D z)) := by
    have hh := (c.continuous_inv z hm).tendsto.comp ht
    have hv' : c.e.symm z = U.D z := (congrArg c.e.symm hv.symm).trans (c.e.left_inv c.mem)
    rw [hv'] at hh
    exact hh
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually self_mem_nhdsWithin,
    hd.eventually (U.isOpen.eventually_mem hp)] with y hy hy' hy''
  have hy₀ : coordinates t U.Y (c.e.symm y) = y :=
    (congrFun hc _).symm.trans (c.e.right_inv hy')
  exact U.coords_inj hy'' (U.D_spec hy).1 (hy₀.trans (U.D_spec hy).2.symm)

theorem sectionOn : SectionOn t U.Y U.D U.height (strip b) := by
  refine ⟨U.D_continuous,?_,fun _ hz => congrArg Prod.fst (U.D_spec hz).2,
    fun _ hz => U.D_value hz⟩
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous.comp_continuousOn
    (U.smooth.continuous.comp_continuousOn U.D_continuous)

theorem D_slice {v : ℝ} (hv : v ∈ Icc 0 b) :
    ContDiffOn ℝ ∞ (fun z => U.height (v,z)) (ball (0:X) 3) ∧
    ∀ z ∈ ball (0:X) 3, ‖fderiv ℝ (fun x => U.height (v,x)) z‖ ≤ 1/100 := by
  let s : J := ⟨v,h.interval.ge hv⟩
  obtain ⟨e,k,_,he,ht,hx,hk,hz⟩ := U.slices s
  have hh : EqOn (fun z => U.height (v,z)) k (ball 0 3) := by
    intro z hZ
    have hm := ht.ge hZ
    have hw : (e.symm z).val ∈ U.W := he.le (e.map_target hm)
    have hc : coordinates t U.Y (e.symm z).val = (v,z) :=
      Prod.ext (e.symm z).property ((hx _).symm.trans (e.right_inv hm))
    have hd : U.D (v,z) = (e.symm z).val := by rw [← hc,U.D_inv hw]
    change U.Y (U.D (v,z)) 0 = k z
    rw [hd,(hz _ hZ).1]
    rfl
  refine ⟨hk.congr hh,fun z hZ => ?_⟩
  rw [(hh.eventuallyEq_of_mem (isOpen_ball.mem_nhds hZ)).fderiv_eq]
  exact (hz _ hZ).2.2.1

theorem vertical {z : X} (hz : z ∈ ball (0:X) 3) {v : ℝ} (hv : v ∈ Ioo 0 b) :
    0 < deriv (fun s => U.height (s,z)) v ∧ deriv (fun s => U.height (s,z)) v ≤ 2 := by
  let D := Ioo 0 b ×ˢ ball (0:X) 3
  have ho : IsOpen D := isOpen_Ioo.prod isOpen_ball
  have hD : D ⊆ strip b := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hs : SectionOn t U.Y U.D U.height D :=
    ⟨U.sectionOn.continuous.mono hD,U.sectionOn.height_continuous.mono hD,
      fun _ hy => U.sectionOn.time _ (hD hy),fun _ hy => U.D_value (hD hy)⟩
  have hm (y) (hy : y ∈ D) := U.registration.atPoint _ (U.D_spec (hD hy)).1
  obtain ⟨hψ,hη⟩ := hs.smooth h U.slab U.smooth U.futureAxis ho
    (fun _ hy => ⟨hy.1,mem_univ _⟩) hm
  have hy : (v,z) ∈ D := ⟨hv,hz⟩
  have hh := h.height_derivatives U.smooth U.futureAxis hs ho hy hψ hη (hm _ hy)
  have hd := ((hη.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasDerivAt (fun s : ℝ => (s,z)) (1,0) v :=
    (hasDerivAt_id' v).prodMk (hasDerivAt_const _ z)
  have he : deriv (fun s => U.height (s,z)) v = fderiv ℝ U.height (v,z) (1,0) := by
    have hh : HasDerivAt (fun s => U.height (s,z)) (fderiv ℝ U.height (v,z) (1,0)) v :=
      hd.comp_hasDerivAt (l := U.height) (f := fun s : ℝ => (s,z)) v hd'
    exact hh.deriv
  rw [he]
  refine ⟨hh.2.1,?_⟩
  have heq := hh.1
  dsimp only at heq
  rw [← hs.value _ hy] at heq
  rw [heq]
  have hi := U.denominator (U.D_spec (hD hy)).1
  exact (div_le_iff₀ (by linarith)).mpr (by linarith [U.lapse (U.D (v,z))])

end SlabChart
end Curvature.Registration.WaveHit
