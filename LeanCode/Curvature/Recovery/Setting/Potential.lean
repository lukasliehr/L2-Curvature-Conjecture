import Curvature.Cartan.Slab.Potential
import Curvature.Connection.Temporal.ChartOperator
import Curvature.Recovery.Setting.Arrays
import Curvature.Recovery.Setting.Linear
import Curvature.Recovery.Setting.Slab

/-!
# The potential and the remainders

Item (4) of `st:remainder-flux:setting`. The numerical curl acts on a triple of arrays of any
shape. The potential is a smooth triple of matrices with skew lowered entries. On every leaf each
of its sixteen entries is the scalar weak inverse of the corresponding entry of `curl A`, with
`u ∈ L⁶`, `du ∈ L²` and the test identity. The six lowered entries above the diagonal determine
the others, since the relation of source and solution is linear. A smooth weak solution solves
`-ΔB = curl A` at every point. The remainders are `E₀ = A - curl B` and
`E_I = d_I A - curl (d_I B)`. All derivatives are those of the smooth representative, so at an
included cap they are the limits from the interior.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Level Mat Setting Skew lower sign)
open DivCurl (arrayNorm arrayNorm_reindex)
open Green (covectorLength pair)
open Harmonic (X volumeMeasure)
open LapseWords (dW)
open Strategy (IsInverse Pair WeakPoisson pairing)

/-! ### Smooth weak solutions on a leaf -/

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {b : BilinearField 𝓘(ℝ,X) N} (hb : IsRiemannian 𝓘(ℝ,X) b) {u w f : N → ℝ}

omit [IsManifold 𝓘(ℝ,X) ∞ N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] in
theorem test_univ {φ : N → ℝ} : Green.Test univ ∞ φ ↔
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ φ ∧ HasCompactSupport φ :=
  and_congr contMDiffOn_univ ⟨fun h => h.comp_homeomorph (Homeomorph.Set.univ N).symm,
    fun h => h.comp_homeomorph (Homeomorph.Set.univ N)⟩

/-- Two continuous inverses of the same source agree at every point. -/
theorem inverse_unique (hu : Continuous u) (hw : Continuous w) {F : (N → ℝ) → ℝ}
    (h : IsInverse hb F u) (h' : IsInverse hb F w) (x : N) : w x = u x := by
  have : (volumeMeasure hb).IsOpenPosMeasure := (hb.open_volume _).2
  exact congrFun ((Continuous.ae_eq_iff_eq (volumeMeasure hb) hw hu).mp
    (h.unique w h'.solution)) x

variable [T2Space N]

/-- For a smooth function the weak differential is the differential. -/
theorem weakPoisson_iff (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u) :
    WeakPoisson hb (pairing hb f) u ↔ MemLp u 6 (volumeMeasure hb) ∧
      MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) ∧
      ∀ φ : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ φ → HasCompactSupport φ →
        ∫ x, pair b (mvfderiv 𝓘(ℝ,X) u) (mvfderiv 𝓘(ℝ,X) φ) x ∂volumeMeasure hb =
          ∫ x, f x * φ x ∂volumeMeasure hb := by
  have hd := LeafHessian.classical_differential hb hu
  constructor
  · rintro ⟨h₆,q,hq,h₂,he⟩
    have ha : ∀ᵐ x ∂volumeMeasure hb, q x = mvfderiv 𝓘(ℝ,X) u x := by
      simpa only [Measure.restrict_univ] using hq.unique hd
    refine ⟨h₆,h₂.ae_eq (ha.mono fun x hx => ?_),fun φ hφ hk => ?_⟩
    · exact congrArg (fun w => √(w ((b x).inverse w))) hx
    · refine Eq.trans ?_ (he φ (test_univ.mpr ⟨hφ,hk⟩))
      exact (integral_congr_ae (ha.mono fun x hx =>
        congrArg (fun w => w ((b x).inverse (mvfderiv 𝓘(ℝ,X) φ x))) hx)).symm
  · rintro ⟨h₆,h₂,he⟩
    exact ⟨h₆,_,hd,h₂,fun φ hφ => he φ (test_univ.mp hφ).1 (test_univ.mp hφ).2⟩

/-- A smooth function is a weak solution for a continuous source exactly when it satisfies both
norm conditions and `-Δu = f` at every point. -/
theorem weakPoisson_pointwise (hu : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u) (hf : Continuous f) :
    WeakPoisson hb (pairing hb f) u ↔ MemLp u 6 (volumeMeasure hb) ∧
      MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) ∧
      ∀ x, -Harmonic.laplacian hb u x = f x := by
  rw [weakPoisson_iff hb hu,LeafHessian.poisson_iff hb hu hf]

theorem inverse_pairing (h : IsInverse hb (pairing hb f) u) {c : ℝ} (hc : c ≠ 0) :
    IsInverse hb (pairing hb fun x => c * f x) fun x => c * u x := by
  have he : (pairing hb fun x => c * f x) = fun φ => c * pairing hb f φ := funext fun φ => by
    rw [pairing,pairing,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => mul_assoc _ _ _)
  rw [he]
  exact inverse_smul h hc

theorem inverse_pairing_zero (h : IsInverse hb (pairing hb f) u) :
    IsInverse hb (pairing hb fun _ => 0) fun _ => 0 := by
  have he : (pairing hb fun _ => 0) = fun _ => 0 := funext fun φ => by
    rw [pairing]
    simp only [zero_mul,integral_zero]
  rw [he]
  exact inverse_zero h

end Leaf

/-! ### The numerical curl and the remainders -/

section Curl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*} {Y : M → Fin 3 × κ → ℝ}

/-- The numerical curl `(curl Y)_i = ∑ ε_{iml} d_m Y_l` of a triple of arrays of one shape. -/
def curl (Y : M → Fin 3 × κ → ℝ) (p : M) (a : Fin 3 × κ) : ℝ :=
  ∑ m, ∑ l, WeylArray.epsilon a.1 m l * C.d (fun q => Y q (l,a.2)) p m

variable {C} in
theorem SmoothArray.curl (h : SmoothArray I Y) : SmoothArray I (curl C Y) := fun a =>
  SmoothScalar.sum _ fun m => SmoothScalar.sum _ fun l =>
    (SmoothScalar.constant _).mul ((h (l,a.2)).directional (C.smooth m.succ))

/-- The spatial connection is a smooth triple of matrices with skew lowered entries. -/
def spatialTriple : Cartan.Potential I M where
  B := C.spatialA
  smooth l := C.smooth_A l.succ
  skew _ p := C.skew p _

/-- The matrices of `curl A`. -/
def curlA : Fin 3 → M → Mat := (spatialTriple C).curl C

theorem curlA_skew (i : Fin 3) (p : M) : Skew (curlA C i p) := (spatialTriple C).skew_curl C i p

theorem curlA_smooth (i : Fin 3) (α β : Fin 4) : SmoothScalar I fun p => curlA C i p α β :=
  (spatialTriple C).smooth_curl C i α β

theorem matrices_curl (B : Cartan.Potential I M) :
    matrices (B.curl C) = curl C (matrices B.B) :=
  funext fun p => funext fun a => B.curl_entry C a.1 a.2.1 a.2.2 p

theorem matrices_curlA : matrices (curlA C) = curl C (matrices C.spatialA) :=
  matrices_curl C (spatialTriple C)

variable (B : Fin 3 → M → Mat)

/-- The remainder `E₀ = A - curl B`. The array `w = T E₀` is `time C (curlError C B)`. -/
def curlError (p : M) (a : Fin 3 × Fin 4 × Fin 4) : ℝ :=
  matrices C.spatialA p a - curl C (matrices B) p a

/-- The remainder `E_I = d_I A - curl (d_I B)`. -/
def wordError (W : List (Fin 3)) (p : M) (a : Fin 3 × Fin 4 × Fin 4) : ℝ :=
  dW C W (fun q => matrices C.spatialA q a) p -
    curl C (fun q c => dW C W (fun z => matrices B z c) q) p a

/-- The array `E_r = (E_I)` over all the words of length `r`. -/
def jetError (r : ℕ) (p : M) (a : (Fin r → Fin 3) × Fin 3 × Fin 4 × Fin 4) : ℝ :=
  wordError C B (List.ofFn a.1) p a.2

theorem wordError_nil : wordError C B [] = curlError C B := rfl

theorem jetError_zero (p : M) : arrayNorm (jetError C B 0 p) = arrayNorm (curlError C B p) := by
  refine Eq.trans (congrArg arrayNorm (funext fun a => ?_))
    (arrayNorm_reindex (Equiv.uniqueProd (Fin 3 × Fin 4 × Fin 4) (Fin 0 → Fin 3))
      (curlError C B p))
  change wordError C B (List.ofFn a.1) p a.2 = curlError C B p a.2
  rw [List.ofFn_zero]
  rfl

variable {B} (hB : ∀ i α β, SmoothScalar I fun p => B i p α β)
include hB

theorem wordError_smooth (W : List (Fin 3)) : SmoothArray I (wordError C B W) := fun a => by
  have h₁ : SmoothArray I (matrices C.spatialA) := fun a => C.smooth_A a.1.succ a.2.1 a.2.2
  have h₂ : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have h₃ {U : M → Fin 3 × Fin 4 × Fin 4 → ℝ} (h : SmoothArray I U) :
      SmoothArray I fun q c => dW C W (fun z => U z c) q :=
    fun c => Connection.Words.composite_smooth (fun i => C.smooth i.succ) W (h c)
  exact (h₃ h₁ a).sub ((h₃ h₂).curl (C := C) a)

theorem curlError_smooth : SmoothArray I (curlError C B) := wordError_smooth C hB []

theorem jetError_smooth (r : ℕ) : SmoothArray I (jetError C B r) :=
  fun a => wordError_smooth C hB (List.ofFn a.1) a.2

omit hB in
/-- The derivatives of a potential along a frame word, again a smooth triple of skew matrices. -/
def derived (B : Cartan.Potential I M) (W : List (Fin 3)) : Cartan.Potential I M where
  B l p := Matrix.of fun α β => dW C W (fun q => B.B l q α β) p
  smooth l α β := Connection.Words.composite_smooth (e := fun i : Fin 3 => C.e i.succ)
    (fun i => C.smooth i.succ) W (B.smooth l α β)
  skew l p := by
    have h := (composite_skew C (B.skew l) (W.map Fin.succ) p).1
    simpa only [composite_spatial] using h

omit hB in
/-- The matrices of `E_I`. Their lowered entries are skew. -/
theorem wordError_matrices (B : Cartan.Potential I M) (W : List (Fin 3)) (p : M) (i : Fin 3) :
    (∀ α β, wordError C B.B W p (i,α,β) =
      ((derived C (spatialTriple C) W).B i p - (derived C B W).curl C i p) α β) ∧
    Skew ((derived C (spatialTriple C) W).B i p - (derived C B W).curl C i p) := by
  refine ⟨fun α β => ?_,fun α β => ?_⟩
  · exact congrArg (dW C W (fun q => C.A i.succ q α β) p - ·)
      ((derived C B W).curl_entry C i α β p).symm
  · have h₁ := (derived C (spatialTriple C) W).skew i p α β
    have h₂ := (derived C B W).skew_curl C i p α β
    simp only [lower,Matrix.of_apply,Matrix.sub_apply,mul_sub] at h₁ h₂ ⊢
    linarith only [h₁,h₂]

omit hB in
theorem matrices_error (B : Cartan.Potential I M) :
    matrices (B.error C) = curlError C B.B := by
  funext p a
  exact congrArg (C.A a.1.succ p a.2.1 a.2.2 - ·) (B.curl_entry C a.1 a.2.1 a.2.2 p)

end Curl

/-! ### The potential on a framed slab -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j)

namespace FramedSlab

/-- On every leaf `u` represents the scalar weak inverse of `f`. -/
def Inverts (f u : M → ℝ) : Prop := ∀ s : J, IsInverse (C.spatial (h.level s))
  (pairing (C.spatial (h.level s)) fun x => f (j s x)) fun x => u (j s x)

/-- Item (4) of `st:remainder-flux:setting`. Each of the sixteen entries of `B_i` is the scalar
weak inverse of the corresponding entry of `(curl A)_i` on every leaf. -/
def IsPotential (B : Cartan.Potential I M) : Prop :=
  ∀ (i : Fin 3) (α β : Fin 4), h.Inverts (fun p => curlA C i p α β) fun p => B.B i p α β

include h in
omit [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)]
  [∀ s, BorelSpace (P s)] in
/-- The restriction of a smooth function to a leaf is smooth. -/
theorem leaf_smooth {f : M → ℝ} (hf : SmoothScalar I f) (s : J) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ fun x => f (j s x) :=
  (Coarea.scalar_contMDiff hf).comp (h.level s).smooth

include h in
omit [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)]
  [∀ s, BorelSpace (P s)] in
/-- The interior of a slab over a long interval is dense, also at the included caps. -/
theorem interior_dense (hJ : Long J) (p : M) : p ∈ closure {q | I.IsInteriorPoint q} := by
  obtain ⟨c⟩ := h.charts hJ p
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  have hc := (c.continuous_inv (c.e p) (c.e.map_source c.mem)).preimage_mem_nhdsWithin
    (by rwa [c.e.left_inv c.mem] : U ∈ 𝓝 (c.e.symm (c.e p)))
  obtain ⟨V,hV,hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hc
  have hr : (fun r : ℝ => (r,(c.e p).2)) ⁻¹' (V ∩ c.W) ∈ 𝓝 (t p) := by
    refine (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds ?_
    rw [← c.time p c.mem]
    exact inter_mem hV (c.isOpen.mem_nhds (c.mem_W c.mem))
  obtain ⟨r,hrV,hrJ⟩ := mem_closure_iff_nhds.mp
    (hJ.domain.subset_closure_interior (h.values hJ p)) _ hr
  have hy : (r,(c.e p).2) ∈ c.e.target := by
    rw [c.target]
    exact ⟨hrV.2,interior_subset hrJ,mem_univ _⟩
  refine ⟨c.e.symm (r,(c.e p).2),hVU ⟨hrV.1,hy⟩,(h.interior_iff hJ _).mpr ?_⟩
  rw [← c.time _ (c.e.map_target hy),c.e.right_inv hy]
  exact hrJ

include h in
omit [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)]
  [∀ s, BorelSpace (P s)] in
/-- At every point, in particular at an included cap, the derivatives of a smooth function along
the frame words are the limits from the interior. -/
theorem cap_limit (hJ : Long J) {f : M → ℝ} (hf : SmoothScalar I f) (W : List (Fin 4)) (p : M) :
    (𝓝[{q | I.IsInteriorPoint q}] p).NeBot ∧
    Tendsto (Connection.Words.composite I C.e W f) (𝓝[{q | I.IsInteriorPoint q}] p)
      (𝓝 (Connection.Words.composite I C.e W f p)) :=
  ⟨mem_closure_iff_nhdsWithin_neBot.mp (h.interior_dense hJ p),
    ((Connection.Words.composite_smooth (fun i => C.smooth i) W
      hf).mdifferentiable.continuous.tendsto p).mono_left nhdsWithin_le_nhds⟩

variable {h} [∀ s, T2Space (P s)]

theorem Inverts.smul {f u : M → ℝ} (hu : h.Inverts f u) {c : ℝ} (hc : c ≠ 0) :
    h.Inverts (fun p => c * f p) fun p => c * u p := fun s => inverse_pairing _ (hu s) hc

theorem Inverts.zero {f u : M → ℝ} (hu : h.Inverts f u) : h.Inverts (fun _ => 0) fun _ => 0 :=
  fun s => inverse_pairing_zero _ (hu s)

omit [∀ s, T2Space (P s)] in
theorem Inverts.unique {f u w : M → ℝ} (hu : h.Inverts f u) (hw : h.Inverts f w)
    (hu' : SmoothScalar I u) (hw' : SmoothScalar I w) (s : J) (x : P s) :
    w (j s x) = u (j s x) :=
  inverse_unique _ (h.leaf_smooth hu' s).continuous (h.leaf_smooth hw' s).continuous (hu s) (hw s) x

private theorem sign_ne (α : Fin 4) : sign α ≠ 0 := fun h => by
  simpa [h] using Connection.sign_mul α

/-- Completing the six lowered entries by skew symmetry gives the prescribed inverse in every
slot. Raising the first index commutes with the curl and with the weak inverse. -/
theorem isPotential_iff {B : Cartan.Potential I M} : h.IsPotential B ↔
    ∀ (i : Fin 3) (a : Pair), h.Inverts (fun p => lower (curlA C i p) a.val.1 a.val.2)
      fun p => lower (B.B i p) a.val.1 a.val.2 := by
  refine ⟨fun hB i a => (hB i _ _).smul (sign_ne _),fun hB i α β => ?_⟩
  have hl (U : Mat) (hU : Skew U) (α β : Fin 4) : U α β = -sign α * lower U β α := by
    have h₁ : sign α * lower U α β = U α β := by
      change sign α * (sign α * U α β) = _
      rw [← mul_assoc,Connection.sign_mul,one_mul]
    rw [← h₁,hU α β]
    ring
  rcases lt_trichotomy α β with hab | rfl | hab
  · have h₀ := (hB i ⟨(α,β),hab⟩).smul (sign_ne α)
    have h₁ (U : Mat) : sign α * lower U α β = U α β := by
      change sign α * (sign α * U α β) = _
      rw [← mul_assoc,Connection.sign_mul,one_mul]
    simpa only [h₁] using h₀
  · have h₁ {U : Mat} (hU : Skew U) : U α α = 0 := by
      have h₂ : sign α * U α α = -(sign α * U α α) := hU α α
      exact (mul_eq_zero.mp (by linarith : sign α * U α α = 0)).resolve_left (sign_ne α)
    simp only [h₁ (curlA_skew C i _),h₁ (B.skew i _)]
    exact (hB i ⟨(0,1),by decide⟩).zero
  · have h₀ := (hB i ⟨(β,α),hab⟩).smul (neg_ne_zero.mpr (sign_ne α))
    simpa only [← hl _ (curlA_skew C i _) α β,← hl _ (B.skew i _) α β] using h₀

/-- A smooth triple with the prescribed inverses in all slots has skew lowered entries on every
leaf, by uniqueness. -/
theorem skew_of_inverts {B : Fin 3 → M → Mat} (hs : ∀ i α β, SmoothScalar I fun p => B i p α β)
    (hB : ∀ i α β, h.Inverts (fun p => curlA C i p α β) fun p => B i p α β) (i : Fin 3) (s : J)
    (x : P s) : Skew (B i (j s x)) := fun α β => by
  have h₀ := (hB i β α).smul (c := -(sign α * sign β))
    (neg_ne_zero.mpr (mul_ne_zero (sign_ne α) (sign_ne β)))
  have h₁ : (fun p => -(sign α * sign β) * curlA C i p β α) = fun p => curlA C i p α β := by
    funext p
    have h₂ : sign α * curlA C i p α β = -(sign β * curlA C i p β α) := curlA_skew C i p α β
    linear_combination (-sign α) * h₂ + curlA C i p α β * Connection.sign_mul α
  rw [h₁] at h₀
  have h₃ := h₀.unique (hB i α β) ((SmoothScalar.constant _).mul (hs i β α)) (hs i α β) s x
  change sign α * B i (j s x) α β = -(sign β * B i (j s x) β α)
  linear_combination sign α * h₃ - sign β * B i (j s x) β α * Connection.sign_mul α

/-- Over a long interval such a triple is a potential. -/
theorem exists_potential_of_inverts (hJ : Long J) {B : Fin 3 → M → Mat}
    (hs : ∀ i α β, SmoothScalar I fun p => B i p α β)
    (hB : ∀ i α β, h.Inverts (fun p => curlA C i p α β) fun p => B i p α β) :
    ∃ B' : Cartan.Potential I M, B'.B = B ∧ h.IsPotential B' := by
  refine ⟨⟨B,hs,fun i p => ?_⟩,rfl,hB⟩
  obtain ⟨x,hx⟩ : p ∈ range (j ⟨t p,h.values hJ p⟩) := by
    rw [(h.level _).full]
    rfl
  exact hx ▸ skew_of_inverts hs hB i _ x

/-- The potential from its six independent lowered entries. -/
theorem exists_potential {u : Fin 3 → Pair → M → ℝ} (hu : ∀ i a, SmoothScalar I (u i a))
    (hi : ∀ i a, h.Inverts (fun p => lower (curlA C i p) a.val.1 a.val.2) (u i a)) :
    ∃ B : Cartan.Potential I M, (∀ i a p, lower (B.B i p) a.val.1 a.val.2 = u i a p) ∧
      h.IsPotential B := by
  let S (i : Fin 3) (p : M) : Mat := Matrix.of fun α β =>
    sign α * Strategy.Slab.skew (fun a => u i a p) α β
  have hl (i : Fin 3) (p : M) (α β : Fin 4) :
      lower (S i p) α β = Strategy.Slab.skew (fun a => u i a p) α β := by
    change sign α * (sign α * _) = _
    rw [← mul_assoc,Connection.sign_mul,one_mul]
  have he (i : Fin 3) (a : Pair) (p : M) : lower (S i p) a.val.1 a.val.2 = u i a p := by
    rw [hl,Strategy.Slab.skew,dif_pos a.property]
  let B : Cartan.Potential I M := {
    B := S
    smooth := fun i α β => by
      refine (SmoothScalar.constant (sign α)).mul (h := fun p =>
        Strategy.Slab.skew (fun a => u i a p) α β) ?_
      unfold Strategy.Slab.skew
      split_ifs with h₁ h₂
      · exact hu i _
      · exact (hu i _).neg
      · exact SmoothScalar.constant 0
    skew := fun i p α β => by rw [hl,hl,Strategy.Slab.skew_symm] }
  refine ⟨B,he,isPotential_iff.mpr fun i a => ?_⟩
  exact (funext (he i a) : (fun p => lower (S i p) a.val.1 a.val.2) = u i a) ▸ hi i a

variable {B : Cartan.Potential I M}

omit [∀ s, T2Space (P s)] in
/-- The restriction of the potential to the leaves is unique. -/
theorem IsPotential.unique (hB : h.IsPotential B) {B' : Cartan.Potential I M}
    (hB' : h.IsPotential B') (i : Fin 3) (s : J) (x : P s) : B'.B i (j s x) = B.B i (j s x) := by
  ext α β
  exact (hB i α β).unique (hB' i α β) (B.smooth i α β) (B'.smooth i α β) s x

/-- The norm conditions and the equation `-ΔB = curl A` at every point of the leaf. -/
theorem IsPotential.poisson (hB : h.IsPotential B) (i : Fin 3) (α β : Fin 4) (s : J) :
    MemLp (fun x => B.B i (j s x) α β) 6 (volumeMeasure (C.spatial (h.level s))) ∧
    MemLp (covectorLength (inducedField 𝓘(ℝ,X) I (j s) g)
      (mvfderiv 𝓘(ℝ,X) fun x => B.B i (j s x) α β)) 2 (volumeMeasure (C.spatial (h.level s))) ∧
    ∀ x, -C.laplacian (h.level s) (fun y => B.B i (j s y) α β) x = curlA C i (j s x) α β := by
  have hs := h.leaf_smooth (B.smooth i α β) s
  obtain ⟨h₆,h₂,he⟩ := (weakPoisson_pointwise _ hs
    (h.leaf_smooth (curlA_smooth C i α β) s).continuous).mp (hB i α β s).solution
  exact ⟨h₆,h₂,fun x => (congrArg Neg.neg (C.laplacian_harmonic (h.level s) hs x)).trans (he x)⟩

end FramedSlab

end Slab

end Curvature.Recovery
