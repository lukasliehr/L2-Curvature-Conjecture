import Curvature.Registration.Graph.Differential

/-!
# Terminal traces on a physical slab

For `st:fm034-2:cap-start`, equality on a relatively open patch of
the terminal leaf determines the differential on the clock kernel.
The normal derivative determines the remaining component. Normal
segments inside an arbitrary open neighborhood then give a relative
neighborhood of the patch by the product homeomorphism.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion Model ClockChart)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,Model)


namespace Physical

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y Z : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X}
    {ν : Einstein.X → Einstein.X} {U₁ V : Set Einstein.X} {W K : Set M}
    (P : Physical I g J t F 0 T γ)

variable {s : J} {D : Set (Leaf J t s)}

include P

theorem terminal_differential (hd : IsOpen D) (hy : ContMDiff I D₄ ∞ Y)
    (hz : ∀ q ∈ D, MDifferentiableAt I D₄ Z q.val)
    (he : ∀ q ∈ D, Z q.val = Y q.val) (hn : ∀ q ∈ D,
      pushedNormal I g t Z q.val = pushedNormal I g t Y q.val) {p : Leaf J t s} (hp : p ∈ D) :
    mvfderiv I Z p.val = mvfderiv I Y p.val := by
  let j := inclusion J t s
  have heq : Z ∘ j =ᶠ[𝓝 p] Y ∘ j := (hd.eventually_mem hp).mono fun q hq => he q hq
  have hj : MDifferentiableAt S I j p := (P.space.slab.smooth s).mdifferentiable (by simp) p
  have h₁ := heq.mfderiv_eq (I := S) (I' := D₄)
  erw [mfderiv_comp (f := j) _ (hz p hp) hj,mfderiv_comp (f := j) _ (hy.mdifferentiable (by simp) p.val) hj] at h₁
  have ht : mvfderiv I Z p.val (normalVelocity I g t p.val) =
      mvfderiv I Y p.val (normalVelocity I g t p.val) := by
    rw [normalVelocity,map_smul,map_smul]
    exact congrArg (fun v => lapse I g t p.val • v) (hn p hp)
  apply ContinuousLinearMap.ext
  intro v
  let w := v - mvfderiv I t p.val v • normalVelocity I g t p.val
  have hw : w ∈ LinearMap.range (mfderiv S I j p).toLinearMap := by
    rw [show j = inclusion J t s from rfl,P.space.slab.tangent_eq_ker]
    change mvfderiv I t p.val w = 0
    unfold w
    rw [map_sub,map_smul,P.space.slab.metric.normalVelocity_clock
      (P.space.slab.timelike p.val),smul_eq_mul,mul_one,sub_self]
  obtain ⟨u,hu⟩ := hw
  have hw' : mvfderiv I Z p.val w = mvfderiv I Y p.val w := by
    rw [← hu]
    exact DFunLike.congr_fun h₁ u
  unfold w at hw'
  rwa [map_sub,map_sub,map_smul,map_smul,ht,sub_left_inj] at hw'

theorem terminal_neighborhood (hs : s.val = T) (hd : IsOpen D)
    (ho : IsOpen W) (hw : ∀ q ∈ D, q.val ∈ W) {R : M → Prop}
    (ht : ∀ q ∈ D, R q.val)
    (hprop : ∀ x : N, P.slice s x ∈ D → ∀ u ∈ Ico 0 T,
      (∀ r ∈ Icc u T, F (r,x) ∈ W) → R (F (u,x))) :
    ∃ O : Set M, IsOpen O ∧ O ⊆ W ∧ (∀ q ∈ D, q.val ∈ O) ∧ ∀ z ∈ O, R z := by
  let O := W ∩ {z | R z}
  refine ⟨interior O,isOpen_interior,interior_subset.trans inter_subset_left,?_,
    fun _ hz => (interior_subset hz).2⟩
  intro q hq
  obtain ⟨x,rfl⟩ := (P.slice s).surjective q
  have hp : P.param.homeo (s,x) ∈ W := hw _ hq
  have hh := P.param.homeo.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hp)
  obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨δ,hδ,hδA⟩ := Metric.nhds_basis_ball.mem_iff.mp hA
  have hB' : B ∩ (P.slice s) ⁻¹' D ∈ 𝓝 x :=
    inter_mem hB ((P.slice s).continuous.continuousAt.preimage_mem_nhds (hd.mem_nhds hq))
  have hbox := P.param.homeo.isOpenMap.image_mem_nhds
    (prod_mem_nhds (Metric.ball_mem_nhds s hδ) hB')
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset hbox
  rintro _ ⟨⟨u,z⟩,⟨hu,hz,hzD⟩,rfl⟩
  refine ⟨hsub ⟨hδA hu,hz⟩,?_⟩
  change R (F (u.val,z))
  have hut : u.val ∈ Icc 0 T := by rw [← P.interval]; exact u.property
  rcases hut.2.eq_or_lt with he|hl
  · rw [he,← hs]
    exact ht _ hzD
  apply hprop z hzD u.val ⟨hut.1,hl⟩
  intro r hr
  have hJ : r ∈ J.carrier := by rw [P.interval]; exact ⟨hut.1.trans hr.1,hr.2⟩
  let v : J := ⟨r,hJ⟩
  have hv : v ∈ Metric.ball s δ := by
    change u ∈ Metric.ball s δ at hu
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,hs,abs_of_nonpos (sub_nonpos.mpr hut.2)] at hu
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,hs,abs_of_nonpos (sub_nonpos.mpr hr.2)]
    exact lt_of_le_of_lt (neg_le_neg (sub_le_sub_right hr.1 T)) hu
  exact hsub (show (v,z) ∈ A ×ˢ B from ⟨hδA hv,hz⟩)

end Physical

end Curvature.Registration
