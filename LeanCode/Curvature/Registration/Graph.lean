import Curvature.Registration.Graph.Identity

/-!
# Implicit differentiation on registered graph domains

For `st:registration:graph-domain` and `st:registration:graph-identities`,
the graph equations on an arbitrary open domain determine its smooth
lift and the derivatives of the height. On closed subintervals the
same lift gives the section used for the normal ball-flow estimate.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,Model)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {R₀ Cb b T : ℝ} {R : ℝ → ℝ}

theorem Radius.continuous (_h : Radius R₀ Cb b T) : Continuous (radius R₀ Cb T) := by
  unfold radius
  fun_prop

theorem Radius.increasing (h : Radius R₀ Cb b T) : StrictMono (radius R₀ Cb T) := by
  intro s t hst
  unfold radius
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left hst _) h.speed) _

theorem Radius.pos (h : Radius R₀ Cb b T) {s : ℝ} (hs : b ≤ s) :
    0 < radius R₀ Cb T s := h.positive.trans_le (h.increasing.monotone hs)

theorem graph_subset_ball : graphDomain b T R ⊆ ballDomain b T R :=
  fun _ hz => ⟨Ioc_subset_Icc_self hz.1,hz.2⟩

theorem ball_subset_graph {s : ℝ} (hs : b < s) : ballDomain s T R ⊆ graphDomain b T R :=
  fun _ hz => ⟨⟨hs.trans_le hz.1.1,hz.1.2⟩,hz.2⟩

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {ψ : Model → M} {η : Model → ℝ} {D : Set Model} {W : Set M}
    {Γ C : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] in
theorem Graph.atPoint (h : Graph I g t Y G N₀ U₁ b T R ψ η) {z : Model}
    (hz : z ∈ graphDomain b T R) : R1At I g t Y G N₀ U₁ (ψ z) := by
  obtain ⟨W,hw,hm⟩ := h.registration
  exact hw.atPoint _ (hm hz)

theorem Graph.ballSection (h : Graph I g t Y G N₀ U₁ b T R ψ η)
    (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y) (h₀ : FutureAxis G N₀ U₁)
    {s : ℝ} (hbs : b < s) : BallSection t (spatial Y) ψ s T R := by
  refine ⟨h.continuous.mono (ball_subset_graph hbs),fun r hr x hx =>
    h.toSectionOn.left (r,x) (ball_subset_graph hbs ⟨hr,hx⟩),?_⟩
  intro r hr x hx
  have hp := h.atPoint (z := (r,x)) (ball_subset_graph hbs ⟨hr,hx⟩)
  obtain ⟨c,heq⟩ := P.clock_inverse hs (spatial_extensions he) (P.coordinates_invertible hY h₀ hp)
  exact ⟨c.e.source,c.open_source.mem_nhds c.mem,by rw [← heq]; exact c.e.injOn⟩

theorem Bounds.velocity (h : Bounds I g t Y G N₀ Q Γ C ψ D)
    (P : Physical I g J t F 0 T γ) {z : Model} (hz : z ∈ D) :
    ‖mvfderiv I (spatial Y) (ψ z) (normalVelocity I g t (ψ z))‖ ≤ C := by
  let p := ψ z
  have hm : g p (normal I g t p) (normalVelocity I g t p) < 0 := by
    rw [normalVelocity,map_smul,smul_eq_mul,P.space.slab.unit,mul_neg_one]
    exact neg_neg_of_pos (P.space.slab.lapse_pos p)
  have hc : Causal.Future I g (normal I g t) p (normalVelocity I g t p) := by
    refine ⟨fun he => ?_,?_,hm⟩
    · rw [he,map_zero] at hm
      exact lt_irrefl _ hm
    · exact (show g p (normalVelocity I g t p) (normalVelocity I g t p) =
          Curvature.lapse I g t p * g p (normal I g t p) (normalVelocity I g t p) from
        congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L (normalVelocity I g t p))
          (map_smul (g p) (Curvature.lapse I g t p) (normal I g t p))).trans_le
            (mul_nonpos_of_nonneg_of_nonpos (P.space.slab.lapse_pos _).le hm.le)
  have he := h.speed z hz _ hc
  rwa [P.space.slab.metric.normalVelocity_clock (P.space.slab.timelike _),mul_one] at he

theorem Physical.graph_identities (P : Physical I g J t F 0 T γ)
    (hs : P.Smooth) (hY : ContMDiff I B ∞ Y) (h₀ : FutureAxis G N₀ U₁)
    (ho : IsOpen D) (ht : D ⊆ Ioo 0 T ×ˢ univ)
    (hw : R1 I g t Y G N₀ U₁ W) (hm : MapsTo ψ D W) (h : SectionOn t Y ψ η D) :
    (∀ p ∈ W, (mfderiv I A (coordinates t Y) p).IsInvertible) ∧
    ContMDiffOn A I ∞ ψ D ∧ ContDiffOn ℝ ∞ η D ∧
    EqOn (coordinates t Y ∘ ψ) id D ∧ InjOn ψ D ∧
    ∀ z ∈ D, let S₀ := pushedNormal I g t Y (ψ z)
             let B₀ := G (Einstein.point (η z) z.2)
             fderiv ℝ η z (1,0) = lapse I g t (ψ z) / (-B₀ S₀ (axis 0)) ∧
             0 < fderiv ℝ η z (1,0) ∧
             (∀ i : Fin 3, fderiv ℝ η z (0,axis i) = B₀ S₀ (axis i.succ) / (-B₀ S₀ (axis 0))) ∧
             mvfderiv I Y (ψ z) (mfderiv A I ψ z (1,0)) = fderiv ℝ η z (1,0) • axis 0 ∧
             (∀ i : Fin 3, mvfderiv I Y (ψ z) (mfderiv A I ψ z (0,axis i)) =
               fderiv ℝ η z (0,axis i) • axis 0 + axis i.succ) ∧
             P.orientation.future (ψ z) (mfderiv A I ψ z (1,0)) := by
  have hr := fun z hz => hw.atPoint _ (hm (x := z) hz)
  obtain ⟨hψ,hη⟩ := h.smooth P hs hY h₀ ho ht hr
  refine ⟨fun p hp => P.coordinates_invertible hY h₀ (hw.atPoint p hp),hψ,hη,
    fun z hz => h.left z hz,h.injective,fun z hz => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.height_derivatives hY h₀ h ho hz hψ hη (hr z hz)
  exact ⟨h₁,h₂,h₃,h.time_push ho hz hψ hη hY,h.spatial_push ho hz hψ hη hY,h₄⟩

end Curvature.Registration
