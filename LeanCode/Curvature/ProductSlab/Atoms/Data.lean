import Curvature.ProductSlab.Atoms.Bands
import Curvature.ProductSlab.Impulse.Data

/-!
# Fixed-phase atom data

Definition `st:fm163-1:atom-data`. The geometric conditions are ellipticity, the lapse bounds and
the signed phase equation, which is void on the single slice of a product with `S = 0`. The array A
consists of the independent lowered entries `(A_i)_{αβ}`, `α < β`, and contains the spatial slots
`g(∇_{e_i}e_j,e_r)`. The spectral space is a real Banach space, which includes complex spaces by
restriction of scalars. The local derivative maps are given on the cylinders `[0,S] × [-L,L]³`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Impulse (SmoothPair component halfWave spectralCore spectralWeight)
open Restart.Completed (Elliptic)
open Strichartz (Coefficients)
open Wave (Point)
open Wave.Normal

/-- The pairs `α < β` of internal indices. -/
abbrev Slot := {q : Fin 4 × Fin 4 // q.1 < q.2}

/-- The independent lowered entries of a spatial frame connection `(A_i)_{αβ}`. -/
abbrev Entries := EuclideanSpace ℝ (Fin 3 × Slot)

/-- The slot of two spatial indices `r < j`. -/
def spatialSlot {r j : Fin 3} (h : r < j) : Slot := ⟨(r.succ,j.succ),Fin.succ_lt_succ_iff.mpr h⟩

/-- The complex and the real-part convention for the paired atoms. -/
inductive Convention
  | complex
  | realPart

/-- The identity or the real part, with real values in ℂ. -/
def Convention.map : Convention → ℂ →L[ℝ] ℂ
  | .complex => ContinuousLinearMap.id ℝ ℂ
  | .realPart => Complex.ofRealCLM.comp Complex.reCLM

theorem Convention.norm_map_le (R : Convention) (z : ℂ) : ‖R.map z‖ ≤ ‖z‖ := by
  cases R with
  | complex => exact le_rfl
  | realPart =>
    change ‖((z.re : ℝ) : ℂ)‖ ≤ ‖z‖
    rw [Complex.norm_real]
    exact Complex.abs_re_le_norm z

namespace Product

variable {S : ℝ} (P : Product S)

/-- The normal derivative `Tv = n⁻¹∂_tv`. -/
def normal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : Point 3 → V) (p : Point 3) :
    V := (P.n p)⁻¹ • timeD 0 S v p

/-- The geometric conditions with the constant Λ. The time derivative exists only for `S > 0`. -/
structure Regular (Λ : ℝ) : Prop where
  elliptic : ∀ {p}, p ∈ strip 0 S → Elliptic (P.leaf p) Λ
  lapse : ∀ {p}, p ∈ strip 0 S → P.n p ∈ Icc (1/2:ℝ) 1
  slope_pos : ∀ σ θ {p}, p ∈ strip 0 S → 0 < ‖P.grad (P.u σ θ) p‖
  signed : 0 < S → ∀ σ θ {p}, p ∈ strip 0 S →
    P.normal (P.u σ θ) p = -σ.val * ‖P.grad (P.u σ θ) p‖

/-- A smooth array of independent entries which contains the spatial connection slots. -/
structure Connection (A : Point 3 → Entries) : Prop where
  smooth : ContDiffOn ℝ ∞ A (strip 0 S)
  spatial : ∀ {p}, p ∈ strip 0 S → ∀ (i : Fin 3) {r j : Fin 3} (h : r < j),
    A p (i,spatialSlot h) = P.connection i r j p

/-- The band bounds and the slice bounds with the constant K. -/
structure Estimates (ψ : Partition) (A : Point 3 → Entries) (K : ℝ) : Prop where
  bands : P.Bands ψ K
  array : P.mixed ⊤ 3 A ≤ ENNReal.ofReal K
  sobolev : ∀ t ∈ Icc 0 S, ∀ v : Space → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
    eLpNorm v 6 (P.μ t) ≤ ENNReal.ofReal K * P.sliceNorm 2 (P.grad fun p => v p.2) t

variable {P}

/-- The estimates persist for larger constants. -/
theorem Estimates.mono {ψ : Partition} {A : Point 3 → Entries} {K K' : ℝ}
    (h : P.Estimates ψ A K) (hK : K ≤ K') : P.Estimates ψ A K' where
  bands := h.bands.mono hK
  array := h.array.trans (ENNReal.ofReal_le_ofReal hK)
  sobolev t ht v hv hc :=
    (h.sobolev t ht v hv hc).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) _)

/-- The entries of A at a spatial slot, in any order of the internal indices. -/
theorem Connection.entry_le {A : Point 3 → Entries} (h : P.Connection A) {p : Point 3}
    (hp : p ∈ strip 0 S) (i r j : Fin 3) : |P.connection i r j p| ≤ ‖A p‖ := by
  rcases lt_trichotomy r j with hj | hj | hj
  · rw [← h.spatial hp i hj]
    exact PiLp.norm_apply_le (A p) _
  · subst hj
    have hs := P.connection_skew hp i r r
    rw [show P.connection i r r p = 0 by linarith,abs_zero]
    exact norm_nonneg _
  · rw [P.connection_skew hp i r j,abs_neg,← h.spatial hp i hj]
    exact PiLp.norm_apply_le (A p) _

variable (P)

/-- The paired atom `Ph = Σ_σS_σ(λ⁻¹h_σ)` of a core pair, or its real part. -/
def atom (R : Convention) (f : Space → ℂ × ℂ) (p : Point 3) : ℂ := R.map (halfWave P.u f p)

variable {f : Space → ℂ × ℂ} (hf : SmoothPair f)

theorem halfWave_sum (p : Point 3) :
    halfWave P.u f p = ∑ ε, P.wave ε (fun ξ => (‖ξ‖:ℂ)⁻¹ * component (f ξ) ε) p := rfl

include hf

theorem halfWave_smooth : ContDiffOn ℝ ∞ (halfWave P.u f) (strip 0 S) :=
  ContDiffOn.sum fun ε _ => P.wave_smooth ε (hf.annular ε)

/-- The atoms of the core are smooth on the closed slab. -/
theorem atom_smooth (R : Convention) : ContDiffOn ℝ ∞ (P.atom R f) (strip 0 S) :=
  R.map.contDiff.comp_contDiffOn (P.halfWave_smooth hf)

end Product

/-- Definition `st:fm163-1:atom-data`, the fixed-phase atom data on the framed product P with the
constant K and the spectral space X. -/
structure AtomData {S : ℝ} (P : Product S) (K : ℝ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X] where
  Λ : ℝ
  regular : P.Regular Λ
  ψ : Partition
  A : Point 3 → Entries
  connection : P.Connection A
  estimates : P.Estimates ψ A K
  /-- The realization of X by classes of pairs `(h₊,h₋)`. -/
  spectral : X →ₗ[ℝ] Coefficients
  spectral_injective : Function.Injective spectral
  dominated : ∀ h, spectralWeight (spectral h) ≤ ENNReal.ofReal ‖h‖
  core_dense : Dense (spectralCore spectral)
  /-- The convention for Ph. -/
  R : Convention
  /-- The maps `h ↦ e_iPh` and `h ↦ e_ie_kPh` on the cylinders. -/
  first : ∀ L : ℝ, Fin 3 → X →L[ℝ] Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))
  second : ∀ L : ℝ, Fin 3 → Fin 3 → X →L[ℝ] Lp ℂ 2 (P.volumeOn (Impulse.cylinder S L))
  first_core : ∀ L i h f, SmoothPair f → spectral h =ᵐ[volume] f →
    first L i h =ᵐ[P.volumeOn (Impulse.cylinder S L)] P.d i (P.atom R f)
  second_core : ∀ L i k h f, SmoothPair f → spectral h =ᵐ[volume] f →
    second L i k h =ᵐ[P.volumeOn (Impulse.cylinder S L)] P.d i (P.d k (P.atom R f))

namespace AtomData

variable {S K : ℝ} {P : Product S} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] (D : AtomData P K X)

include D in
theorem one_le : 1 ≤ K := D.estimates.bands.one_le

/-- The data at a larger constant, with the same spectral space and local maps. -/
def enlarge {K' : ℝ} (hK : K ≤ K') : AtomData P K' X :=
  { D with estimates := D.estimates.mono hK }

end AtomData

end Curvature.ProductSlab.FixedPhase

/-- The slab of the impulse data satisfies the geometric conditions of the atom data. -/
theorem Curvature.ProductSlab.Impulse.Slab.product_regular {S Λ : ℝ}
    (G : Curvature.ProductSlab.Impulse.Slab S Λ) : G.product.Regular Λ where
  elliptic hp := G.leaf_elliptic hp
  lapse hp := G.lapse hp
  slope_pos σ θ p hp := by
    rw [G.product.norm_grad hp]
    exact G.slope_pos σ θ hp
  signed _ σ θ p hp := by
    rw [G.product.norm_grad hp]
    exact G.signed σ θ hp
