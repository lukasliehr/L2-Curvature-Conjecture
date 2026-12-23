import Curvature.ProductSlab.Completed.FaceBridge

/-!
# Weak derivative pairs of traces and their norms

For `st:restart:completed-wave:evolution`. The pair `(∇_P,ℓ)` of the traces of an array of local
`H¹` classes is unique almost everywhere on each face, so its norm is a function of the array. For
a sequence of smooth arrays with Cauchy face norms the traces of the limit have such pairs, the
smooth pairs converge uniformly over all faces, and so do the suprema of the norms.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open Wave (Point dx)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

/-- Quantities with errors tending to zero in both directions converge. -/
theorem error_limit {G e : ℕ → ℝ≥0∞} {g : ℝ≥0∞} (h₁ : ∀ j, G j ≤ g + e j)
    (h₂ : ∀ j, g ≤ G j + e j) (he : Tendsto e atTop (𝓝 0)) : Tendsto G atTop (𝓝 g) := by
  have hu : Tendsto (fun j => g + e j) atTop (𝓝 g) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have hl : Tendsto (fun j => g - e j) atTop (𝓝 g) := by
    have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := g) (f := atTop)) he
      (.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun j => tsub_le_iff_right.mpr (h₂ j)) h₁

/-- Suprema over any index set converge if the errors tend to zero uniformly. -/
theorem supremum_limit {I : Type*} {G e : ℕ → I → ℝ≥0∞} {g : I → ℝ≥0∞}
    (h₁ : ∀ j i, G j i ≤ g i + e j i) (h₂ : ∀ j i, g i ≤ G j i + e j i)
    (he : Tendsto (fun j => ⨆ i, e j i) atTop (𝓝 0)) :
    Tendsto (fun j => ⨆ i, G j i) atTop (𝓝 (⨆ i, g i)) :=
  error_limit (fun j => iSup_le fun i => (h₁ j i).trans (add_le_add (le_iSup g i)
      (le_iSup (e j) i))) (fun j => iSup_le fun i => (h₂ j i).trans (add_le_add (le_iSup (G j) i)
        (le_iSup (e j) i))) he

variable {S : ℝ} {D : Data S} {W : Window S} {lam K : ℝ} {ι : Type*} [Fintype ι]

namespace Face

/-- (U,V) is the pair of the weak derivatives `(∇_P,ℓ)` of the traces of the array h, and it is
square integrable on the face. -/
structure WeakPair (H : Face D W) (h : ι → ℝ × Space → ℂ)
    (U : W.J × Space → EuclideanSpace ℂ (ι × Fin 3)) (V : W.J × Space → EuclideanSpace ℂ ι) :
    Prop where
  grad : MemLp U 2 H.measure
  ray : MemLp V 2 H.measure
  weak : ∀ i, ∃ u, H.IsTrace (h i) u ∧ H.IsGradient u (fun k q => U q (i,k)) fun q => V q i

/-- The norm `‖∇_Ph‖_{L²(dν_H)} + ‖ℓh‖_{L²(dν_H)}` of the weak derivatives of the traces. It is
infinite if there is no square integrable pair. -/
def weakNorm (H : Face D W) (h : ι → ℝ × Space → ℂ) : ℝ≥0∞ :=
  ⨅ (U) (V) (_ : H.WeakPair h U V), eLpNorm U 2 H.measure + eLpNorm V 2 H.measure

variable {H : Face D W} {h h' : ι → ℝ × Space → ℂ}
  {U U' : W.J × Space → EuclideanSpace ℂ (ι × Fin 3)} {V V' : W.J × Space → EuclideanSpace ℂ ι}

theorem WeakPair.unique (p : H.WeakPair h U V) (p' : H.WeakPair h U' V') :
    U =ᵐ[H.measure] U' ∧ V =ᵐ[H.measure] V' := by
  have hi (i) : (∀ k, (fun q => U q (i,k)) =ᵐ[H.measure] fun q => U' q (i,k)) ∧
      (fun q => V q i) =ᵐ[H.measure] fun q => V' q i := by
    obtain ⟨u,hu,gu⟩ := p.weak i
    obtain ⟨u',hu',gu'⟩ := p'.weak i
    exact (gu.congr (hu.unique hu') (fun _ => .rfl) .rfl).unique gu'
  constructor
  · filter_upwards [ae_all_iff.mpr fun a : ι × Fin 3 => (hi a.1).1 a.2] with q hq
    exact PiLp.ext hq
  · filter_upwards [ae_all_iff.mpr fun i => (hi i).2] with q hq
    exact PiLp.ext hq

theorem WeakPair.norm_eq (p : H.WeakPair h U V) :
    H.weakNorm h = eLpNorm U 2 H.measure + eLpNorm V 2 H.measure := by
  refine le_antisymm (iInf_le_of_le U (iInf_le_of_le V (iInf_le _ p))) ?_
  refine le_iInf fun U' => le_iInf fun V' => le_iInf fun p' => ?_
  rw [eLpNorm_congr_ae (p.unique p').1,eLpNorm_congr_ae (p.unique p').2]

/-- A finite norm gives a square integrable weak pair. -/
theorem weakPair_of_finite (hf : H.weakNorm h < ⊤) : ∃ U V, H.WeakPair h U V := by
  by_contra! hn
  refine hf.ne (iInf_eq_top.mpr fun U => iInf_eq_top.mpr fun V => iInf_eq_top.mpr fun p => ?_)
  exact absurd p (hn U V)

theorem WeakPair.congr (p : H.WeakPair h U V)
    (he : ∀ i, h i =ᵐ[volume.restrict (openStrip W.a W.b)] h' i) : H.WeakPair h' U V :=
  ⟨p.grad,p.ray,fun i => let ⟨u,hu,g⟩ := p.weak i; ⟨u,hu.congr (he i),g⟩⟩

/-- The norm depends only on the classes of the entries on the open strip. -/
theorem weakNorm_congr (H : Face D W)
    (he : ∀ i, h i =ᵐ[volume.restrict (openStrip W.a W.b)] h' i) : H.weakNorm h = H.weakNorm h' :=
  iInf_congr fun _ => iInf_congr fun _ => iInf_congr_Prop
    ⟨fun p => p.congr he,fun p => p.congr fun i => (he i).symm⟩ fun _ => rfl

/-- For a smooth representative in the open strip the weak pair is the classical one. -/
theorem WeakPair.classical (p : H.WeakPair h U V)
    (hs : ∀ i, ContDiffOn ℝ ∞ (h' i) (openStrip W.a W.b))
    (he : ∀ i, h i =ᵐ[volume.restrict (openStrip W.a W.b)] h' i) :
    U =ᵐ[H.measure] H.gradArray h' ∧ V =ᵐ[H.measure] H.rayValues h' := by
  have hi (i) := (p.weak i).imp fun u hu =>
    (smooth_representative (hs i) (he i) hu.1).2 hu.2
  choose u hu using hi
  constructor
  · filter_upwards [ae_all_iff.mpr fun a : ι × Fin 3 => (hu a.1).1 a.2] with q hq
    exact PiLp.ext hq
  · filter_upwards [ae_all_iff.mpr fun i => (hu i).2] with q hq
    exact PiLp.ext hq

omit [Fintype ι] in
theorem array_continuous {f : ι → ℝ × Space → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Wave.Normal.strip W.a W.b)) (H : Face D W) :
    Continuous (H.gradArray f) ∧ Continuous (H.rayValues f) :=
  ⟨(PiLp.continuous_toLp 2 fun _ : ι × Fin 3 => ℂ).comp
      (continuous_pi fun a => (H.pair_continuous (hf a.1)).1 a.2),
    (PiLp.continuous_toLp 2 fun _ : ι => ℂ).comp
      (continuous_pi fun i => (H.pair_continuous (hf i)).2)⟩

omit [Fintype ι] in
theorem array_sub {f g : ι → ℝ × Space → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Wave.Normal.strip W.a W.b))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (Wave.Normal.strip W.a W.b)) (H : Face D W) :
    H.gradArray (fun i z => f i z - g i z) = (fun q => H.gradArray f q - H.gradArray g q) ∧
      H.rayValues (fun i z => f i z - g i z) = fun q => H.rayValues f q - H.rayValues g q :=
  ⟨funext fun q => PiLp.ext fun a => H.gradOf_sub (hf a.1) (hg a.1) q a.2,
    funext fun q => PiLp.ext fun i => H.rayOf_sub (hf i) (hg i) q⟩

end Face

/-- The supremum over all faces of the norms of the weak derivative pairs of the traces. -/
def Data.weakFaces (D : Data S) (W : Window S) (h : ι → ℝ × Space → ℂ) : ℝ≥0∞ :=
  ⨆ H : Face D W, H.weakNorm h

/-- The weak derivative pairs of the traces of a limit, and the convergence of the smooth pairs and
of their norms uniformly over all faces. -/
theorem Data.pair_limit {f : ℕ → ι → ℝ × Space → ℂ} {h : ι → ℝ × Space → ℂ}
    {P : ι → Fin 4 → ℝ × Space → ℂ}
    (hf : ∀ j i, ContDiffOn ℝ ∞ (f j i) (Wave.Normal.strip W.a W.b))
    (l : ∀ i, H1Limit W.a W.b (fun j => f j i) (h i) (P i)) (hs : ∀ j, D.pairFaces W (f j) < ⊤)
    (hc : Tendsto (fun p : ℕ × ℕ => D.pairFaces W fun i z => f p.1 i z - f p.2 i z) atTop
      (𝓝 0)) :
    ∃ (U : Face D W → W.J × Space → EuclideanSpace ℂ (ι × Fin 3))
      (V : Face D W → W.J × Space → EuclideanSpace ℂ ι),
      (∀ H : Face D W, H.WeakPair h (U H) (V H)) ∧
      Tendsto (fun j => ⨆ H : Face D W,
        (eLpNorm (fun q => H.gradArray (f j) q - U H q) 2 H.measure +
          eLpNorm (fun q => H.rayValues (f j) q - V H q) 2 H.measure)) atTop (𝓝 0) ∧
      Tendsto (fun j => D.pairFaces W (f j)) atTop (𝓝 (D.weakFaces W h)) := by
  have hfo (j i) : ContDiffOn ℝ ∞ (f j i) (openStrip W.a W.b) := (hf j i).mono openStrip_subset
  have hm (j) (H : Face D W) : MemLp (H.gradArray (f j)) 2 H.measure ∧
      MemLp (H.rayValues (f j)) 2 H.measure := by
    have h₁ := (le_iSup (fun H : Face D W => eLpNorm (H.gradArray (f j)) 2 H.measure +
      eLpNorm (H.rayValues (f j)) 2 H.measure) H).trans_lt (hs j)
    have h₂ := Face.array_continuous (hf j) H
    exact ⟨⟨h₂.1.aestronglyMeasurable,le_self_add.trans_lt h₁⟩,
      ⟨h₂.2.aestronglyMeasurable,le_add_self.trans_lt h₁⟩⟩
  choose u hu using fun H : Face D W => H.exists_traces hfo l
  obtain ⟨U,V,h₁,h₂,h₃⟩ := D.face_limit hfo l hm (hc.congr fun p => iSup_congr fun H => by
    rw [(Face.array_sub (hf p.1) (hf p.2) H).1,(Face.array_sub (hf p.1) (hf p.2) H).2])
      (u := u) fun H => (hu H).2.2
  have hp (H : Face D W) : H.WeakPair h (U H) (V H) :=
    ⟨(h₁ H).1,(h₁ H).2,fun i => ⟨_,(hu H).2.2 i,h₂ H i⟩⟩
  refine ⟨U,V,hp,h₃,?_⟩
  have key {κ : Type _} [Fintype κ] {x y : W.J × Space → EuclideanSpace ℂ κ}
      {ν : Measure (W.J × Space)} (hx : MemLp x 2 ν) (hy : MemLp y 2 ν) :
      eLpNorm x 2 ν ≤ eLpNorm y 2 ν + eLpNorm (fun q => x q - y q) 2 ν ∧
        eLpNorm y 2 ν ≤ eLpNorm x 2 ν + eLpNorm (fun q => x q - y q) 2 ν := by
    constructor
    · refine le_trans (le_of_eq ?_) (eLpNorm_add_le hy.1 (hx.1.sub hy.1) one_le_two)
      exact congrArg (eLpNorm · 2 ν) (funext fun q => (add_sub_cancel _ _).symm)
    · refine le_trans (le_of_eq ?_) (eLpNorm_sub_le hx.1 (hx.1.sub hy.1) one_le_two)
      exact congrArg (eLpNorm · 2 ν) (funext fun q => (sub_sub_cancel _ _).symm)
  refine supremum_limit (fun j H => ?_) (fun j H => ?_) h₃
  · rw [(hp H).norm_eq]
    refine (add_le_add (key (hm j H).1 (h₁ H).1).1 (key (hm j H).2 (h₁ H).2).1).trans_eq ?_
    exact add_add_add_comm _ _ _ _
  · rw [(hp H).norm_eq]
    refine (add_le_add (key (hm j H).1 (h₁ H).1).2 (key (hm j H).2 (h₁ H).2).2).trans_eq ?_
    exact add_add_add_comm _ _ _ _

end Curvature.ProductSlab
