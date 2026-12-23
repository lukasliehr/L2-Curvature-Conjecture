import Curvature.Aggregation.SignedPrefix.Geometry
import Curvature.Optical.Lapse.FixedExterior.Bound

/-!
# The normal end of a signed prefix

For Definition `st:fm147-2:physical-data`. The exterior chart of the normal labels is the identity
on `|x| > R₀`. Every phase of the ordered pair is smooth there, up to both time faces, and the
increasing one satisfies the hypotheses on the phase in Lemma `st:lapse:fixed-exterior:bound`. The
witnesses of this lemma at `(K,R₀,R₁,B)` form a predicate for products over `ℝ³`, and the exterior
cutoff `1 - χ₀` has a derivative bound.
-/

open Filter Set Manifold IsManifold MeasureTheory
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (ChartPlane Space Sphere)
open Mixed (derivs)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Lapse.FixedExterior
open Optical.NormalData (Event Family Model Sign minus plus)
open Optical.PhaseSlab (flatVolume size sliceVolume)
open Optical.Slab (side)
open Sobolev (MultiIndex axis directional)

/-! ### The chart -/

/-- The exterior chart `{|x| > R₀}` of the normal labels. -/
def normalEnd (R₀ : ℝ) : OpenPartialHomeomorph Space Space :=
  OpenPartialHomeomorph.ofSet (outside R₀) (outside_open R₀)

theorem normalEnd_atlas (R₀ : ℝ) : normalEnd R₀ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space :=
  (mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨contMDiffOn_id,contMDiffOn_id⟩

/-- A family which is smooth by local extension is smooth on the closed slab times the sphere. -/
theorem jointOn_of_param {J : Time.Domain} {U : Family}
    (h : Optical.Slab.SmoothParam Model J.carrier U) :
    JointOn (side J.carrier Space) fun z : (ℝ × Space) × Sphere => U (z.1.1,z.1.2,z.2) := by
  rintro ⟨⟨t,x⟩,θ⟩ ⟨⟨ht,-⟩,-⟩
  let ψ := chartAt ChartPlane θ
  obtain ⟨O,f,ho,hO,hf,he⟩ := (Optical.Slab.product_iff.mp h (chartAt Space x)
    (chart_mem_maximalAtlas _) ψ (chart_mem_maximalAtlas θ) t ht x (mem_chart_source _ _) θ
      (mem_chart_source _ _)).open_extension
  let κ : (ℝ × Space) × Sphere → ℝ × Space × ChartPlane := fun z => (z.1.1,z.1.2,ψ z.2)
  have hκ : ContMDiffAt (𝓘(ℝ,ℝ × Space).prod (𝓡 2)) 𝓘(ℝ,ℝ × Space × ChartPlane) ∞ κ
      ((t,x),θ) := by
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ,ChartPlane) ∞ ψ θ :=
      (contMDiffOn_chart (I := 𝓡 2)).contMDiffAt (ψ.open_source.mem_nhds (mem_chart_source _ θ))
    have h2 : ContMDiffAt (𝓘(ℝ,ℝ × Space).prod (𝓡 2)) 𝓘(ℝ,ℝ × Space) ∞
        (fun z : (ℝ × Space) × Sphere => z.1) ((t,x),θ) := contMDiffAt_fst
    have h3 : ContMDiffAt (𝓘(ℝ,ℝ × Space).prod (𝓡 2)) 𝓘(ℝ,ChartPlane) ∞
        (fun z : (ℝ × Space) × Sphere => ψ z.2) ((t,x),θ) :=
      ContMDiffAt.comp (g := ψ) (f := fun z : (ℝ × Space) × Sphere => z.2) ((t,x),θ) h1
        contMDiffAt_snd
    have h4 : ContMDiffAt (𝓘(ℝ,ℝ × Space).prod (𝓡 2)) 𝓘(ℝ,(ℝ × Space) × ChartPlane) ∞
        (fun z : (ℝ × Space) × Sphere => (z.1,ψ z.2)) ((t,x),θ) := h2.prodMk_space h3
    have h5 : ContDiff ℝ ∞ fun w : (ℝ × Space) × ChartPlane => (w.1.1,w.1.2,w.2) := by fun_prop
    exact h5.contMDiff.contMDiffAt.comp ((t,x),θ) h4
  have hO' : κ ((t,x),θ) ∈ O := hO
  have hf' : ContMDiffAt 𝓘(ℝ,ℝ × Space × ChartPlane) 𝓘(ℝ,ℝ) ∞ f (κ ((t,x),θ)) :=
    (hf.contDiffAt (ho.mem_nhds hO')).contMDiffAt
  refine ((hf'.comp ((t,x),θ) hκ).contMDiffWithinAt).congr_of_eventuallyEq ?_ ?_
  · have h1 : ∀ᶠ z in 𝓝 (((t,x),θ) : (ℝ × Space) × Sphere), κ z ∈ O ∧ z.2 ∈ ψ.source :=
      (hκ.continuousAt.eventually (ho.mem_nhds hO')).and
        (continuousAt_snd.eventually (ψ.open_source.mem_nhds (mem_chart_source _ θ)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1,self_mem_nhdsWithin] with z hz hs
    have h2 : f (κ z) = U (z.1.1,z.1.2,ψ.symm (ψ z.2)) := he ⟨⟨hs.1.1,mem_univ _⟩,hz.1⟩
    rw [Function.comp_apply,h2,ψ.left_inv hz.2]
  · have h2 : f (κ ((t,x),θ)) = U (t,x,ψ.symm (ψ θ)) := he ⟨⟨ht,mem_univ _⟩,hO'⟩
    rw [Function.comp_apply,h2,ψ.left_inv (mem_chart_source _ θ)]

/-! ### Witnesses of the exterior lemma -/

/-- The numbers `η₀,C` are witnesses of Lemma `st:lapse:fixed-exterior:bound` at `(K,R₀,R₁,B)` for
every normal product `[0,S] × ℝ³` with `0 < S ≤ 1`, both for scalars and for vectors. -/
structure ExteriorWitness (K R₀ R₁ B η₀ C : ℝ) : Prop where
  threshold : 0 < η₀
  constant : 0 < C
  bound : ∀ {S : ℝ} (hS : 0 < S), S ≤ 1 →
    ∀ {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
      {χ : OpenPartialHomeomorph Space Space} {u : ℝ × Space × Sphere → ℝ} {η : ℝ} {E : ℤ → ℝ}
      {q : Space → ℂ}, ExteriorPhase D χ u R₀ → 0 < η → η ≤ min ratio η₀ →
      Envelope R₀ (K*η) E → ExteriorBounds D χ u K R₀ E → ExteriorCutoff χ B R₁ q →
      ∀ (m : ℕ) {r : ℕ}, r ≤ 1 → ∀ {s₀ s₁ : ℝ} {h : Space → ℂ}, AnnulusDatum s₀ s₁ h →
        (∀ t ∈ Icc 0 S,
          eLpNorm (fun x => size D (t,x) (operator D u q m r h (t,x))) 2 (sliceVolume D t) ≤
            ENNReal.ofReal (C * η * ratio^m) * eLpNorm h 2 volume) ∧
        eLpNorm (fun p => size D p (operator D u q m r h p)) 2 (flatVolume D) ≤
          ENNReal.ofReal (C * η * ratio^m) * eLpNorm h 2 volume

/-- Lemma `st:lapse:fixed-exterior:bound` supplies witnesses at all admissible parameters. -/
theorem exists_exteriorWitness {K R₀ R₁ B : ℝ} (hK : 1 ≤ K) (hR₀ : 1 ≤ R₀) (hR₁ : 2 * R₀ < R₁)
    (hB : 1 ≤ B) : ∃ η₀ C : ℝ, ExteriorWitness K R₀ R₁ B η₀ C := by
  obtain ⟨η₀,h1,C,h2,h3⟩ := exterior_bound hK hR₀ hR₁ hB
  exact ⟨η₀,C,h1,h2,fun hS hS1 _ _ _ _ _ _ hP h0 hη hE hb hq m _ hr _ _ _ hd =>
    (h3 hS hS1 hP h0 hη hE hb hq m hr hd).2.2⟩

/-- A smaller threshold and a larger constant are witnesses as well. -/
theorem ExteriorWitness.mono {K R₀ R₁ B η₀ η₁ C C' : ℝ} (h : ExteriorWitness K R₀ R₁ B η₀ C)
    (h0 : 0 < η₁) (h1 : η₁ ≤ η₀) (hC : C ≤ C') : ExteriorWitness K R₀ R₁ B η₁ C' where
  threshold := h0
  constant := h.constant.trans_le hC
  bound hS hS1 _ _ _ η _ _ hP hη0 hη hE hb hq m _ hr _ _ _ hd := by
    obtain ⟨h2,h3⟩ := h.bound hS hS1 hP hη0 (hη.trans (min_le_min le_rfl h1)) hE hb hq m hr hd
    have h4 : ENNReal.ofReal (C * η * ratio^m) ≤ ENNReal.ofReal (C' * η * ratio^m) := by
      have h5 : (0:ℝ) ≤ ratio := by rw [ratio]; norm_num
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
    exact ⟨fun t ht => (h2 t ht).trans (mul_le_mul_left h4 _),h3.trans (mul_le_mul_left h4 _)⟩

/-! ### The exterior cutoff -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The exterior cutoff `q_ext = 1 - χ₀`. -/
def PrefixChoices.outer (C : PrefixChoices p) (x : Space) : ℂ := ((1 - C.χ₀ x : ℝ) : ℂ)

private theorem directional_tail {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) {c : ℂ}
    (hc : HasCompactSupport fun x => f x - c) (l : List Space) :
    ContDiff ℝ ∞ (directional l f) ∧ ∃ c', HasCompactSupport fun x => directional l f x - c' := by
  induction l with
  | nil => exact ⟨hf,c,hc⟩
  | cons v l ih =>
    obtain ⟨h1,c',h2⟩ := ih
    refine ⟨(h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,0,?_⟩
    have h3 : (fun x => directional (v::l) f x - 0) =
        fun x => fderiv ℝ (fun x => directional l f x - c') x v := by
      funext x
      rw [sub_zero,fderiv_sub_const]
      rfl
    rw [h3]
    exact h2.fderiv_apply (𝕜 := ℝ) v

/-- The cutoff `1 - χ₀` is supported in `|x| ≥ 2R₁` and its derivatives through order four are
bounded. -/
theorem PrefixChoices.exists_outer_bound (C : PrefixChoices p) :
    ∃ B : ℝ, 1 ≤ B ∧ ExteriorCutoff (normalEnd C.R₀) B C.R₁ C.outer := by
  have hs : ContDiff ℝ ∞ C.outer :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub C.smooth)
  have hc : HasCompactSupport fun x => C.outer x - 1 := by
    have h1 : (fun x => C.outer x - 1) = fun x => (Complex.ofRealCLM (-C.χ₀ x) : ℂ) := by
      funext x
      simp [PrefixChoices.outer]
    rw [h1]
    exact (C.compact.neg).comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hb (γ : MultiIndex 3) : ∃ B : ℝ, ∀ x, ‖derivs axis γ C.outer x‖ ≤ B := by
    obtain ⟨h1,c',h2⟩ := directional_tail hs hc ((Mixed.word γ).map axis)
    obtain ⟨B,hB⟩ := (h1.continuous.sub continuous_const).bounded_above_of_compact_support h2
    refine ⟨B + ‖c'‖,fun x => ?_⟩
    have h3 := norm_add_le (directional ((Mixed.word γ).map axis) C.outer x - c') c'
    rw [sub_add_cancel] at h3
    exact h3.trans (add_le_add (hB x) le_rfl)
  choose B hB using hb
  let I : Finset (MultiIndex 3) := Fintype.piFinset fun _ => Finset.range 5
  have hR := C.lt_R₁
  have h0 := C.one_le_R₀
  refine ⟨1 + ∑ γ ∈ I, |B γ|,le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    hs.contMDiff,fun x hx => ?_,fun γ hγ y _ => ?_⟩
  · have h1 : 2 * C.R₁ < ‖x‖ := by
      by_contra h
      refine hx ?_
      rw [PrefixChoices.outer,C.one x (not_lt.mp h),sub_self,Complex.ofReal_zero]
    exact ⟨show C.R₀ < ‖x‖ by linarith,h1.le⟩
  · have h1 : γ ∈ I := Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans hγ))
    have h2 := (hB γ y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |B γ|) (fun _ _ => abs_nonneg _) h1))
    exact h2.trans (by linarith)

end Curvature.Aggregation
