import Curvature.ClassicalLapse.Continuation.Flow

/-!
# Common normal families on compact initial segments

Part 20, `st:classical-lapse:continuation:bounds`. Keep the actual
label fields as functions of the real clock. Only their domains of
estimates are restricted. Each segment uses the same initial atlas,
comparison and Sobolev constant.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open ClassicalLapse (tensorSize tensor_size_top flow_comparison EndData)
local notation "S" => 𝓘(ℝ,X)
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {b b' κ r : ℝ}

open ClassicalLapse (InitialCharts m₀)
open Tensor (ofFormField)

open ClassicalLapse (Family packetAt m₀_nonneg)

private theorem sobolev_transfer {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] {g g' : BilinearField S Y} (hg : IsRiemannian S g)
    (hg' : IsRiemannian S g') (he : g = g') {c : ℝ} :
    Hilbert.ManifoldEnergy.SobolevBound hg c → Hilbert.ManifoldEnergy.SobolevBound hg' c := by
  subst g'
  exact id

variable {P : EndData D} (hd : d.Smooth) (C : InitialCharts P)
    (hb : 0 < b) (hJ : Ico 0 b ⊆ J.carrier) {A : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j))

include hd C hb hJ hκ hA hk hp

theorem prefix_family (hr : 0 < r) (hrb : r < b) :
    ∃ U : Family C.A 0 r 0, U.g = d.product.metric ∧ U.k = d.product.second d.space ∧
      U.n = d.labelLapse ∧ U.c = C.c ∧ U.S₀ = C.S₀ ∧ U.K ≤ κ ∧
      ∀ j, U.Q j ≤ m₀ D + b*A 0 + A j := by
  letI := P.noncompact
  have hsub : Icc 0 r ⊆ J.carrier := fun _ h => hJ ⟨h.1,h.2.trans_lt hrb⟩
  let σ := fun s (hs : s ∈ Icc 0 r) => (⟨s,hsub hs⟩ : J)
  have he (s) (hs : s ∈ Icc 0 r) : (σ s hs).val < b := hs.2.trans_lt hrb
  have hr' (i) := d.labelRegular hd hr hsub (C.A.chart i) (C.A.atlas i)
  have h₁ : (⨆ s : Icc 0 r, ⨆ p, ENNReal.ofReal
      ((d.product.riemannian d.space (σ s.val s.property)).tensorNorm
        (ofFormField (d.product.second d.space s.val) p))) ≤ ENNReal.ofReal κ :=
    iSup_le fun s => iSup_le fun p => ENNReal.ofReal_le_ofReal
      (d.label_point hκ hk (σ s.val s.property) (he s.val s.property) p)
  have h₂ (j : ℕ) : (⨆ s : Icc 0 r, packetAt (d.product.riemannian d.space (σ s.val s.property))
      (d.labelledDatum (σ s.val s.property)).k_regular j) ≤ ENNReal.ofReal (m₀ D + b*A 0 + A j) :=
    iSup_le fun s => d.label_packet hd C hb hJ hκ hA hk hp (σ s.val s.property) (he s.val s.property) j
  let U : Family C.A 0 r 0 := {
    lt := hr
    base_mem := left_mem_Icc.mpr hr.le
    g := d.product.metric
    k := d.product.second d.space
    n := d.labelLapse
    metric := fun s hs => d.product.riemannian d.space (σ s hs)
    k_regular := fun s hs => (d.labelledDatum (σ s hs)).k_regular
    symmetric := fun s hs => (d.labelledDatum (σ s hs)).symmetric
    n_smooth := fun s hs => d.labelSmooth hd (σ s hs)
    g_reg := fun i j l => (hr' i j l).1
    k_reg := fun i j l => (hr' i j l).2.1
    n_reg := fun i => (hr' i 0 0).2.2
    evolution := fun s hs p v w => (d.labelEvol hd (σ s hs) p v w).mono hsub
    second := fun s hs p v w => (d.labelSecond (σ s hs) p v w).mono hsub
    trace := fun s hs p => (d.labelConstraints (σ s hs) p).1
    lapse := fun s hs p => d.maximal_lapse (σ s hs) p
    n_range := fun s hs => d.labelRange hd (σ s hs)
    c := C.c
    one := C.one
    comparison := by rw [d.initial_metric]; exact C.comparison
    initial_g := by rw [d.initial_metric]; exact C.initial_g
    initial_k := by rw [d.initial_second]; exact C.initial_k
    k_finite := h₁.trans_lt ENNReal.ofReal_lt_top
    packet_finite := fun j => (h₂ j).trans_lt ENNReal.ofReal_lt_top
    S₀ := C.S₀
    sobolev := sobolev_transfer D.metric _ d.initial_metric.symm C.sobolev
    normalized := fun s hs => d.labelNormalized (σ s hs) }
  exact ⟨U,rfl,rfl,rfl,rfl,rfl,ENNReal.toReal_le_of_le_ofReal hκ h₁,
    fun j => ENNReal.toReal_le_of_le_ofReal
      (add_nonneg (add_nonneg (m₀_nonneg D) (mul_nonneg hb.le (hA _))) (hA j)) (h₂ j)⟩

end Curvature.Development
