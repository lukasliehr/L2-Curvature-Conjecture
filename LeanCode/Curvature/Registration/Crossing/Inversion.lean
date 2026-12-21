import Curvature.Registration.Crossing.Inversion.Lift
import Curvature.Registration.Crossing.Containment
import Curvature.Registration.Crossing.Extend.Local
import Curvature.Registration.Crossing.Extend.Strict

/-!
# Extension to the lower time and the case of the initial face

For `sc:registration:crossing-cap`, the extended height is the zeroth
target coordinate. On every vertical line up to and including the rim
its limit is bounded by the height at the midpoint, strictly below the
terminal height. If the lower time is zero, every label with strict
radius has a relative neighbourhood in the full clock slab. Its lift
therefore has an open image with the isometry identities throughout.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing
open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {ψ ψ' : Model → M} {η η' : Model → ℝ}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X} {R₀ Cb b T Γ C : ℝ}

theorem inversion (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y) (h₀ : FutureAxis G N₀ U₁)
    (hr : Radius R₀ Cb b T) (gr : Graph I g t Y G N₀ U₁ b T (radius R₀ Cb T) ψ η)
    (hc : IsCompact (closure (lowerBranch b T (radius R₀ Cb T) ψ)))
    (hd : ∀ z ∈ graphDomain b T (radius R₀ Cb T), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψ z))
    (hf : ∀ p ∈ closure (lowerBranch b T (radius R₀ Cb T) ψ),
      ClosedData I g t Y L G N₀ U₁ Q Γ C p) :
    ∃ ψ' η', Extension t Y b T (radius R₀ Cb T) ψ η ψ' η' ∧
      ∀ z ∈ edgeDomain b T (radius R₀ Cb T), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψ' z) := by
  let R := radius R₀ Cb T
  let D := graphDomain b T R
  let W := edgeDomain b T R
  obtain ⟨ψ',hψ,hψ',hl⟩ := lift P hs hY he h₀ hr gr.toSectionOn hc hd hf
  let u := fun p => Y p 0
  let η' := u ∘ ψ'
  have hu : Continuous u := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hY.continuous
  have hold : EqOn η' η D := by
    intro z hz
    change Y (ψ' z) 0 = η z
    rw [hψ' hz,gr.value z hz,Einstein.point_time]
  have hsec : SectionOn t Y ψ' η' W := by
    refine ⟨hψ,hu.comp_continuousOn hψ,fun z hz => congrArg Prod.fst (hl z hz).1,?_⟩
    intro z hz
    have hh : Einstein.spacePart (Y (ψ' z)) = z.2 := congrArg Prod.snd (hl z hz).1
    exact (Einstein.point_spacePart _).symm.trans (congrArg (Einstein.point (η' z)) hh)
  have hlim (x : X) (hx : x ∈ closedBall (0:X) (R b)) :
      Tendsto (fun s => ψ (s,x)) (𝓝[>] b) (𝓝 (ψ' (b,x))) :=
    (hl _ (edge_mem hx)).2.2.comp (column_tendsto hr hx)
  have hlim' (x : X) (hx : x ∈ closedBall (0:X) (R b)) :
      Tendsto (fun s => η (s,x)) (𝓝[>] b) (𝓝 (η' (b,x))) := by
    apply (hu.continuousAt.tendsto.comp (hlim x hx)).congr'
    filter_upwards [Ioc_mem_nhdsGT hr.lower.2] with s hs'
    exact congrArg (fun y : Einstein.X => y 0) (gr.value _ (column_mem hr hx hs'))
  refine ⟨ψ',η',⟨hsec,hψ',hold,hlim,hlim',?_⟩,fun z hz => (hl z hz).2.1⟩
  intro x hx
  obtain ⟨s,hbs,hst⟩ := exists_between hr.lower.2
  have hs' := column_mem hr hx (show s ∈ Ioc b T from ⟨hbs,hst.le⟩)
  have ht := column_mem hr hx (right_mem_Ioc.mpr hr.lower.2)
  have hle : η' (b,x) ≤ η (s,x) := by
    apply le_of_tendsto (hlim' x hx)
    filter_upwards [Ioo_mem_nhdsGT hbs] with r hrr
    exact (gr.vertical_lt P hs hY h₀ hr
      (column_mem hr hx ⟨hrr.1,(hrr.2.trans hst).le⟩) hs' hrr.2).le
  exact hle.trans_lt ((gr.vertical_lt P hs hY h₀ hr hs' ht hst).trans_eq (gr.terminal x ht.2))

theorem initial_face (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y) (h₀ : FutureAxis G N₀ U₁)
    (hr : Radius R₀ Cb 0 T) (hb : Bounds I g t Y G N₀ Q Γ C ψ
      (graphDomain 0 T (radius R₀ Cb T)))
    (ext : Extension t Y 0 T (radius R₀ Cb T) ψ η ψ' η')
    (hd : ∀ z ∈ edgeDomain 0 T (radius R₀ Cb T), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψ' z)) :
    let D := ballDomain 0 T (radius R₀ Cb T)
    Bounds I g t Y G N₀ Q Γ C ψ' D ∧ R1 I g t Y G N₀ U₁ (ψ' '' D) := by
  intro D
  have hh (z) (hz : z ∈ D) := hd z (ball_subset_edge hz)
  refine ⟨⟨hb.one,hb.positive,fun z hz => (hh z hz).lapse,fun z hz => (hh z hz).tilt,
    fun z hz => (hh z hz).speed,fun z hz => (hh z hz).mem⟩,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨c,hc,_,ha⟩ := ext.on_ball.local_inverse P hs hY he h₀
      (fun z hz => (hh z hz).r1) z hz
    have hm : coordinates t Y (ψ' z) = z := ext.toSectionOn.left z (ball_subset_edge hz)
    have hcont : ContinuousAt (coordinates t Y) (ψ' z) :=
      (coordinates_smooth hs.1.clock hY).continuous.continuousAt
    have hmem : ∀ᶠ p in 𝓝 (ψ' z), coordinates t Y p ∈ D := by
      have hgap : IsOpen {y : Model | ‖y.2‖ < radius R₀ Cb T y.1} :=
        isOpen_lt continuous_snd.norm (hr.continuous.comp continuous_fst)
      have hpos : coordinates t Y (ψ' z) ∈ {y : Model | ‖y.2‖ < radius R₀ Cb T y.1} := by
        rw [hm]
        exact hz.2
      filter_upwards [hcont.preimage_mem_nhds (hgap.mem_nhds hpos)] with p hp
      exact ⟨P.interval ▸ P.space.slab.values p,hp⟩
    have hto := hcont.tendsto
    rw [hm] at hto
    have ht : Tendsto (coordinates t Y) (𝓝 (ψ' z)) (𝓝[D] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hto,hmem⟩
    filter_upwards [hmem,ht.eventually ha,c.open_source.mem_nhds c.mem] with p hp hp' hsrc
    exact ⟨_,hp,hp'.2.symm.trans ((congrArg c.e.symm (congrFun hc p).symm).trans
      (c.e.left_inv hsrc))⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hh z hz).r1

end Curvature.Registration.Crossing
