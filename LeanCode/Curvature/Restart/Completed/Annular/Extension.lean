import Curvature.FIO.Branch.Smooth
import Curvature.Geometry.Clock
import Curvature.Measure.Coarea.Boundary
import Curvature.Restart.Completed.Annular.Taylor
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One extension for all angles

First step of `st:fm149-1:parametric`. A function on `X × S²` which is smooth by local extension
has, near each point of a chart of `X`, a single smooth extension for all angles. The local
extensions are glued on `E × S²` by a smooth partition of unity, which preserves the prescribed
values because these form convex conditions.
-/

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Restart.Completed.Annular

open Angular (Sphere)
open Coarea (ExtendsAt)
open Initial.Differentiate (unit)
open Sobolev (Domain)

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞ω}

/-- Class `C^n` by local extension in every chart, including at a time cap. -/
def LocallyExtends (I : ModelWithCorners ℝ E H) (n : ℕ∞ω) (f : X → F) : Prop :=
  ∀ p a : X, p ∈ (extChartAt I a).source →
    ExtendsAt n (extChartAt I a).target (extChartAt I a p) (f ∘ (extChartAt I a).symm)

/-- For real functions this is the smoothness convention of the time slabs. -/
theorem smoothScalar_iff {t : X → ℝ} : SmoothScalar I t ↔ LocallyExtends I ∞ t := by
  constructor
  · intro h p a hp
    obtain ⟨τ,D,hτ⟩ := h p a hp
    refine ⟨τ,D,hτ.isOpen,hτ.mem,hτ.smooth,fun y hy => ?_⟩
    have he := hτ.agrees _ ((extChartAt I a).map_target hy.1)
      (by rw [(extChartAt I a).right_inv hy.1]; exact hy.2)
    rwa [(extChartAt I a).right_inv hy.1] at he
  · intro h p a hp
    obtain ⟨τ,D,hD,hm,hs,he⟩ := h p a hp
    refine ⟨τ,D,hD,hm,hs,fun z hz hd => ?_⟩
    have h' := he ⟨(extChartAt I a).map_source hz,hd⟩
    rwa [Function.comp_apply,(extChartAt I a).left_inv hz] at h'

theorem LocallyExtends.const (c : F) : LocallyExtends I n (fun _ : X => c) := fun _ _ _ =>
  ⟨fun _ => c,univ,isOpen_univ,mem_univ _,contDiffOn_const,fun _ _ => rfl⟩

section Glue

variable {G K A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace K]
    {J : ModelWithCorners ℝ G K} [TopologicalSpace A] [ChartedSpace K A] [IsManifold J ∞ A]

/-- The local extension near one angle. -/
theorem exists_piece {u : X × A → F} (hu : LocallyExtends (I.prod J) ∞ u) {p a : X}
    (hp : p ∈ (extChartAt I a).source) (θ : A) :
    ∃ (N : Set (E × A)) (V : E × A → F), IsOpen N ∧ (extChartAt I a p,θ) ∈ N ∧
      ContMDiffOn (𝓘(ℝ,E).prod J) 𝓘(ℝ,F) ∞ V N ∧
        ∀ z ∈ (extChartAt I a).source, ∀ θ', (extChartAt I a z,θ') ∈ N →
          V (extChartAt I a z,θ') = u (z,θ') := by
  let ψ := extChartAt J θ
  have hs : (p,θ) ∈ (extChartAt (I.prod J) (a,θ)).source := by
    rw [extChartAt_prod]
    exact ⟨hp,mem_extChartAt_source θ⟩
  obtain ⟨φ,D,hD,hm,hφ,he⟩ := hu (p,θ) (a,θ) hs
  rw [extChartAt_prod] at hm he
  let s : Set (E × A) := univ ×ˢ ψ.source
  have hs' : IsOpen s := isOpen_univ.prod (isOpen_extChartAt_source θ)
  have hk : ContMDiffOn (𝓘(ℝ,E).prod J) 𝓘(ℝ,E × G) ∞ (fun w : E × A => (w.1,ψ w.2)) s := by
    refine contMDiffOn_fst.prodMk_space ?_
    refine (contMDiffOn_extChartAt (I := J) (n := ∞) (x := θ)).comp contMDiffOn_snd ?_
    exact fun w hw => by simpa [ψ] using hw.2
  refine ⟨s ∩ (fun w => (w.1,ψ w.2)) ⁻¹' D,fun w => φ (w.1,ψ w.2),
    hk.continuousOn.isOpen_inter_preimage hs' hD,⟨⟨mem_univ _,mem_extChartAt_source θ⟩,hm⟩,
    hφ.contMDiffOn.comp (hk.mono inter_subset_left) fun w hw => hw.2,fun z hz θ' hw => ?_⟩
  have h := he ⟨⟨(extChartAt I a).map_source hz,ψ.map_source hw.1.2⟩,hw.2⟩
  refine h.trans (congrArg u (Prod.ext ?_ ?_))
  · exact (extChartAt I a).left_inv hz
  · exact ψ.left_inv hw.1.2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [CompactSpace A] [T2Space A]

/-- Near a point of a chart one smooth function on `E × A` extends `u` for all angles in the
compact manifold `A`. -/
theorem exists_extension {u : X × A → F} (hu : LocallyExtends (I.prod J) ∞ u) {p a : X}
    (hp : p ∈ (extChartAt I a).source) :
    ∃ r > 0, ∃ V : E × A → F, ContMDiff (𝓘(ℝ,E).prod J) 𝓘(ℝ,F) ∞ V ∧
      ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ closedBall (extChartAt I a p) r →
        ∀ θ, V (extChartAt I a z,θ) = u (z,θ) := by
  set c := extChartAt I a p
  choose N V hN hc hV he using fun θ => exists_piece hu hp θ
  have hU : IsOpen (⋃ θ, N θ) := isOpen_iUnion hN
  obtain ⟨S,B,hS,-,hcS,hB,hSB⟩ := generalized_tube_lemma (isCompact_singleton (x := c))
    (isCompact_univ (X := A)) hU (by
      rintro ⟨x,θ⟩ ⟨rfl,-⟩
      exact mem_iUnion.mpr ⟨θ,hc θ⟩)
  obtain ⟨r,hr,hrS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hS.mem_nhds (hcS (mem_singleton c)))
  let T (w : E × A) : Set F := {v | ∀ z ∈ (extChartAt I a).source,
    extChartAt I a z = w.1 → w.1 ∈ closedBall c r → v = u (z,w.2)}
  have hT (w : E × A) : Convex ℝ (T w) := by
    intro v hv v' hv' s s' hs hs' h z hz hw hb
    rw [hv z hz hw hb,hv' z hz hw hb,← add_smul,h,one_smul]
  have hl (w : E × A) : ∃ U ∈ 𝓝 w, ∃ g : E × A → F,
      ContMDiffOn (𝓘(ℝ,E).prod J) 𝓘(ℝ,F) (⊤ : ℕ∞) g U ∧ ∀ y ∈ U, g y ∈ T y := by
    by_cases hw : w.1 ∈ closedBall c r
    · obtain ⟨θ,hθ⟩ := mem_iUnion.mp (hSB (mk_mem_prod (hrS hw) (hB (mem_univ w.2))))
      refine ⟨N θ,(hN θ).mem_nhds hθ,V θ,hV θ,?_⟩
      rintro ⟨x,θ'⟩ hy z hz rfl -
      exact he θ z hz θ' hy
    · exact ⟨Prod.fst ⁻¹' (closedBall c r)ᶜ,
        (isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds hw,fun _ => 0,
        contMDiffOn_const,fun y hy z _ _ hb => (hy hb).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ,E).prod J) hT hl
  exact ⟨r,hr,g,g.contMDiff,fun z hz hb θ => hg (extChartAt I a z,θ) z hz rfl hb⟩

end Glue

/-- The extension as a function of the frequency away from the origin. -/
theorem frequency_smooth {V : E × Sphere → F}
    (hV : ContMDiff (𝓘(ℝ,E).prod (𝓡 2)) 𝓘(ℝ,F) ∞ V) :
    ContDiffOn ℝ ∞ (fun w : E × Domain 3 => V (w.1,unit w.2)) (univ ×ˢ {0}ᶜ) := by
  intro w hw
  have h : ContMDiffAt 𝓘(ℝ,E × Domain 3) (𝓘(ℝ,E).prod (𝓡 2)) ∞
      (fun w : E × Domain 3 => (w.1,unit w.2)) w :=
    contDiffAt_fst.contMDiffAt.prodMk
      ((FIO.Branch.smooth_unit hw.2).comp w contDiffAt_snd.contMDiffAt)
  exact ((hV _).comp w h).contDiffAt.contDiffWithinAt

end Curvature.Restart.Completed.Annular
