import Curvature.Weighted.Elliptic.Frames
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Closedness of the scalar chart subspace

In `st:fd016-1:ae-hilbert`, take one subsequence for the finitely
many coordinate and derivative classes. Only the values of the
functions are needed to pass the compatibility identities to the
limit. The higher coordinates are retained for the mixed graph spaces.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

/-- Finite simultaneous subsequence extraction. -/
theorem finite_subseq {J E : Type*} [Fintype J] [TopologicalSpace E]
    {f : ℕ → J → X → E} {g : J → X → E}
    (h : ∀ i (k : ℕ → ℕ), StrictMono k → ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => f (k (l n)) i x) atTop (𝓝 (g i x))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, ∀ᵐ x ∂volume,
      Tendsto (fun n => f (k n) i x) atTop (𝓝 (g i x)) := by
  classical
  have aux (S : Finset J) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ S, ∀ᵐ x ∂volume,
      Tendsto (fun n => f (k n) i x) atTop (𝓝 (g i x)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨k,hk,hS⟩ := ih
      obtain ⟨l,hl,hi⟩ := h i k hk
      refine ⟨k ∘ l,hk.comp hl,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      · exact (hS j hj).mono fun _ hv => hv.comp hl.tendsto_atTop
  obtain ⟨k,hk,hv⟩ := aux Finset.univ
  exact ⟨k,hk,fun i => hv i (Finset.mem_univ _)⟩

namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℕ} {δ : ℝ}

private theorem end_subseq {u : ℕ → Hs ℝ ℝ ⊤ s δ} {v : Hs ℝ ℝ ⊤ s δ}
    (hu : Tendsto u atTop (𝓝 v)) (α : JetIndex s) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => derivative ⊤ α.val (Hs.repr (u (k n))) x) atTop
        (𝓝 (derivative ⊤ α.val (Hs.repr v) x)) := by
  have hc : Continuous (fun z : Hs ℝ ℝ ⊤ s δ => z.val α) :=
    (PiLp.continuous_apply _ _ α).comp continuous_subtype_val
  have ht : Tendsto (fun n => (u n).val α) atTop (𝓝 (v.val α)) := (hc.tendsto v).comp hu
  obtain ⟨k,hk,he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  rw [← vol_top]
  filter_upwards [he,ae_all_iff.mpr (fun n => Hs.derivative_eq (u (k n)) α),
    Hs.derivative_eq v α] with x hx hn hv
  rw [hv]
  exact ((tendsto_const_nhds (x := (factor δ α.val x)⁻¹)).smul hx).congr fun n => (hn n).symm

private theorem core_subseq {u : ℕ → Core s ℝ} {v : Core s ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (α : JetIndex s) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => derivative ⊤ α.val (Core.value (u (k n))) x) atTop
        (𝓝 (derivative ⊤ α.val (Core.value v) x)) := by
  have ht : Tendsto (fun n => Core.jet (u n) α) atTop (𝓝 (Core.jet v α)) :=
    ((Core.continuous_jet α).tendsto v).comp hu
  obtain ⟨k,hk,he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [he,ae_all_iff.mpr (fun n => Core.derivative_ae (u (k n)) α),
    Core.derivative_ae v α] with x hx hn hv
  rw [hv]
  exact hx.congr fun n => (hn n).symm

set_option maxHeartbeats 400000 in
/-- The whole-space multi-index limits in every chart. -/
theorem partial_subseq {u : ℕ → A.Frames s δ} {v : A.Frames s δ}
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ (q : A.Index) (α : JetIndex s), ∀ᵐ x ∂volume,
      Tendsto (fun n => derivative ⊤ α.val (A.read (u (k n)) q) x) atTop
        (𝓝 (derivative ⊤ α.val (A.read v q) x)) := by
  let f (z : A.Frames s δ) (i : A.Index × JetIndex s) :=
    derivative ⊤ i.2.val (A.read z i.1)
  suffices hh : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i : A.Index × JetIndex s, ∀ᵐ x ∂volume,
      Tendsto (fun n => f (u (k n)) i x) atTop (𝓝 (f v i x)) by
    obtain ⟨k,hk,hp⟩ := hh
    exact ⟨k,hk,fun q α => hp (q,α)⟩
  refine finite_subseq (f := fun n => f (u n)) (g := f v) ?_
  rintro ⟨i|j,α⟩ k hk
  · have hc : Continuous (fun z : A.Frames s δ => z.fst i) := by fun_prop
    exact end_subseq (u := fun n => (u (k n)).fst i) (v := v.fst i)
      ((hc.tendsto v).comp (hu.comp hk.tendsto_atTop)) α
  · have hc : Continuous (fun z : A.Frames s δ => z.snd j) := by fun_prop
    exact core_subseq (u := fun n => (u (k n)).snd j) (v := v.snd j)
      ((hc.tendsto v).comp (hu.comp hk.tendsto_atTop)) α

theorem read_subseq {u : ℕ → A.Frames s δ} {v : A.Frames s δ}
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ q, ∀ᵐ x ∂volume,
      Tendsto (fun n => A.read (u (k n)) q x) atTop (𝓝 (A.read v q x)) := by
  obtain ⟨k,hk,hp⟩ := A.partial_subseq hu
  exact ⟨k,hk,fun q => by simpa only [zeroIndex_val,derivative_zero] using hp q (zeroIndex s)⟩

theorem closed (s : ℕ) (δ : ℝ) : IsClosed (A.compatible s δ : Set (A.Frames s δ)) := by
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  obtain ⟨k,_,ht⟩ := A.read_subseq hv
  intro q
  have hb := A.scalarPiece_tendsto q
    (A.assemble_chart_tendsto (A.atlas q) (z := fun n => A.read (u (k n))) ht)
  have he (n) : A.read (u (k n)) q =ᵐ[volume]
      A.scalarPiece (A.assemble (A.read (u (k n)))) q := hu (k n) q
  filter_upwards [ht q,hb,ae_all_iff.mpr he] with x hx hy hz
  exact tendsto_nhds_unique (hx.congr hz) hy

instance spaceComplete : CompleteSpace (A.Space s δ) :=
  (A.closed s δ).isComplete.completeSpace_coe

variable [MeasurableSpace M] [BorelSpace M]

theorem subseq (hg : IsRiemannian I g) {v : ℕ → A.Space s δ} {u : A.Space s δ}
    (h : Tendsto v atTop (𝓝 u)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ p ∂Harmonic.volumeMeasure hg,
      Tendsto (fun n => A.repr (v (k n)) p) atTop (𝓝 (A.repr u p)) := by
  obtain ⟨k,hk,ht⟩ := A.read_subseq (tendsto_subtype_rng.mp h)
  refine ⟨k,hk,Hilbert.ManifoldEnergy.ae_of_charts hg fun c hc => ?_⟩
  exact A.assemble_chart_tendsto hc (z := fun n => A.read (v (k n)).val) ht

end CoreAtlas
end Curvature.Weighted.Elliptic
