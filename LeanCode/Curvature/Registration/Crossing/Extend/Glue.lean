import Curvature.Registration.Crossing.Extend.Width

/-!
# Gluing the old graph to a common inverse

For `sc:registration:crossing-cap`, on a two-sided open layer the
piecewise section coincides with the smooth inverse. Its image has
an open physical neighbourhood with (R1), obtained by union with the
old registration neighbourhood.
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.CommonInverse
open Harmonic (X)
open Temporal (Model)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ : Set Einstein.X} {R₀ Cb b T d δ : ℝ} {R : ℝ → ℝ}
    {ψ : Model → M} {ψb : X → M} {η : Model → ℝ}
    {W : Set M} {e : OpenPartialHomeomorph M Model}

def join (e : OpenPartialHomeomorph M Model) (ψ : Model → M) (b : ℝ) (z : Model) : M :=
  if b < z.1 then ψ z else e.symm z

theorem join_old : EqOn (join e ψ b) ψ (graphDomain b T R) := fun _ hz => if_pos hz.1.1

theorem join_lower {z : Model} (hz : z.1 ≤ b) : join e ψ b z = e.symm z :=
  if_neg hz.not_gt

theorem join_graph (h : CommonInverse I t Y U₁ b T R ψ ψb W e)
    (hg : Graph I g t Y G N₀ U₁ b T R ψ η)
    (hT : b < T) (hR : Continuous R) (hd : 0 < d) (hY : Continuous Y)
    (hsub : layer b d R ⊆ e.target)
    (hu : ∀ z ∈ layer b d R, b < z.1 → e.symm z = ψ z)
    (ha : ∀ z ∈ layer b d R, R1At I g t Y G N₀ U₁ (e.symm z)) :
    Graph I g t Y G N₀ U₁ (b-d) T R (join e ψ b) (fun z => Y (join e ψ b z) 0) := by
  let D := graphDomain (b-d) T R
  let L := layer b d R
  let φ := join e ψ b
  have ho : IsOpen L := layer_open b d hR
  have he : EqOn φ e.symm L := by
    intro z hz
    by_cases hzb : b < z.1
    · exact (if_pos hzb).trans (hu z hz hzb).symm
    exact join_lower (le_of_not_gt hzb)
  have hc : ContinuousOn φ D := by
    intro z hz
    by_cases ht : b < z.1
    · have hD : graphDomain b T R ∈ 𝓝[D] z := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          ((isOpen_Ioi.preimage continuous_fst).mem_nhds ht)] with y hy hy'
        exact ⟨⟨hy',hy.1.2⟩,hy.2⟩
      have hz' : z ∈ graphDomain b T R := ⟨⟨ht,hz.1.2⟩,hz.2⟩
      exact ((hg.continuous _ hz').mono_of_mem_nhdsWithin hD).congr_of_eventuallyEq_of_mem
        (mem_of_superset hD (fun _ hy => join_old hy)) hz
    have hm := ho.mem_nhds (layer_lower hd hz (le_of_not_gt ht))
    exact ((e.continuousOn_symm.mono hsub).continuousAt hm).continuousWithinAt.congr_of_eventuallyEq_of_mem
      ((he.eventuallyEq_of_mem hm).filter_mono nhdsWithin_le_nhds) hz
  have hF (z) (hz : z ∈ D) : coordinates t Y (φ z) = z := by
    by_cases ht : b < z.1
    · have hz' : z ∈ graphDomain b T R := ⟨⟨ht,hz.1.2⟩,hz.2⟩
      exact (congrArg (coordinates t Y) (join_old (e := e) hz')).trans (hg.toSectionOn.left _ hz')
    have hm := layer_lower hd hz (le_of_not_gt ht)
    exact (congrArg (coordinates t Y) (he hm)).trans (h.right (hsub hm))
  have hsec : SectionOn t Y φ (fun z => Y (φ z) 0) D := by
    refine ⟨hc,(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).continuous.comp_continuousOn
      (hY.comp_continuousOn hc),fun z hz => congrArg Prod.fst (hF z hz),fun z hz => ?_⟩
    have hh : Einstein.spacePart (Y (φ z)) = z.2 := congrArg Prod.snd (hF z hz)
    exact (Einstein.point_spacePart _).symm.trans (congrArg (Einstein.point _) hh)
  refine ⟨hsec,?_,?_⟩
  · obtain ⟨U,hU,hm⟩ := hg.registration
    let V := e.source ∩ e ⁻¹' L
    have hv : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source ho
    refine ⟨U ∪ V,⟨hU.openSet.union hv,?_⟩,?_⟩
    · rintro p (hp|hp)
      · exact hU.atPoint p hp
      have ha' := ha (e p) hp.2
      rwa [e.left_inv hp.1] at ha'
    · intro z hz
      by_cases ht : b < z.1
      · have hz' : z ∈ graphDomain b T R := ⟨⟨ht,hz.1.2⟩,hz.2⟩
        rw [join_old hz']
        exact Or.inl (hm hz')
      have hl := layer_lower hd hz (le_of_not_gt ht)
      rw [join_lower (le_of_not_gt ht)]
      exact Or.inr ⟨e.map_target (hsub hl),show e (e.symm z) ∈ L by rwa [e.right_inv (hsub hl)]⟩
  · intro x hx
    have hz : (T,x) ∈ graphDomain b T R := ⟨⟨hT,le_rfl⟩,hx⟩
    rw [join_old hz,hg.value _ hz,Einstein.point_time,hg.terminal x hx]

theorem layer_registration (h : CommonInverse I t Y U₁ b T (radius R₀ Cb T) ψ ψb W e)
    (hg : Graph I g t Y G N₀ U₁ b T (radius R₀ Cb T) ψ η)
    (hcap : ∀ x ∈ closedBall (0:X) (radius R₀ Cb T b), R1At I g t Y G N₀ U₁ (ψb x))
    (hnew : ∀ z : Model, z.1 ∈ Ioo (b-δ) b → ‖z.2‖ < radius R₀ Cb T z.1 →
      R1At I g t Y G N₀ U₁ (e.symm z))
    (hd : d ≤ δ)
    (hu : ∀ z ∈ layer b d (radius R₀ Cb T), b < z.1 →
        z ∈ graphDomain b T (radius R₀ Cb T) ∧ e.symm z = ψ z) :
    ∀ z ∈ layer b d (radius R₀ Cb T), R1At I g t Y G N₀ U₁ (e.symm z) := by
  rintro ⟨s,x⟩ hz
  rcases lt_trichotomy s b with ht|rfl|ht
  · have hh : -d < s-b := (abs_lt.mp hz.1).1
    exact hnew _ ⟨show b-δ < s by linarith,ht⟩ hz.2
  · have hx : x ∈ closedBall (0:X) (radius R₀ Cb T s) := mem_closedBall_zero_iff.mpr hz.2.le
    rw [(h.cap _ hx).2]
    exact hcap x hx
  obtain ⟨hm,he⟩ := hu _ hz ht
  rw [he]
  exact hg.atPoint hm

end Curvature.Registration.CommonInverse
