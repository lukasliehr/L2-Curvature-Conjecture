import Curvature.Aggregation.AngularProducts.Pair
import Curvature.Aggregation.CapTransfer.Contraction
import Curvature.Aggregation.PrefixData.Angular.RadialCaps
import Curvature.Aggregation.PrefixData.Parameters
import Curvature.Optical.HessianProjection.NonaffinityCurrent

/-!
# Spectral variables for an ordered cap pair

Definition `st:fd147-3:pair-notation`. A spectral choice consists of `p, j`, a macrocap `Ω` and a
Borel datum `h₀` which vanishes off the frequencies of the annulus with a direction in `Ω`. Every
`L²` class with this support has such a representative. For an ordered pair `(ν,ν')` of separated
centres of `Γ(Ω)` the file introduces `Λ = 2^j`, `θ = |ν-ν'|`, `r = √Λθ ≥ r_*`, the closed caps,
the masses `γ_σ` and the caps of Definition `st:fm139-1:cap-data` with `w_σ = √Λ(N_ω-N_σ)`. The
slots of the symbol come before the increment slots. In the second slot the cap of `conj Z` is
formed first and then conjugated, so the frequency integrand contains `Z conj h₀`. Both slots use
the same datum `h₀`, each with its own angular weight. The weight of the rank `k` is
`D_k = C_D(Ac_*)^k(1+k)^4`, with `C_D ≥ 1` chosen after the parameters and a finite list of
prefactors, before the scale, the pair and the datum.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation

open Angular (Space Sphere σ)
open CapInputs (blockSwap pairSection)
open CapInputs.Point (amplitude)
open CapTransfer (conjArray)
open Initial.Differentiate (unit)
open Optical
open Optical.NormalData (Event)
open PrefixData (cap_polar)
open Spectral (angularMul)
open TransportCap (Cap SliceFrame)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}

/-- Every `L²` class which is supported almost everywhere at the frequencies of the annulus with a
direction in the macrocap `Ω_k` has a Borel representative which is zero off this set. -/
theorem SignedPrefix.exists_spectral (X : SignedPrefix C S η) (j r : ℕ) (k : Fin C.caps.K₀)
    (h₀ : Spectral.classes ((X.system j).cell ((X.system j).Ω k))) :
    ∃ s : SpectralChoice X, s.j = j ∧ s.r = r ∧ s.k = k ∧ s.h =ᵐ[volume] h₀.val ∧
      eLpNorm s.h 2 volume = ‖h₀.val‖ₑ := by
  obtain ⟨h,h₁,-,h₂⟩ := (X.system j).exists_cell_representative k h₀
  exact ⟨⟨j,r,k,h,h₁.datum⟩,rfl,rfl,rfl,h₁.ae_eq,h₂⟩

/-- The fields of an ordered pair of angles. The normals are `N = N_ω` and `N' = N_ω'`, and the
products are taken in the metric `g_t` of the slice. -/
theorem SignedPrefix.pair_fields (X : SignedPrefix C S η) (q : Event) (ω ω' : Sphere) (l l' : ℝ) :
    let s := X.datum.slab.slice q (X.N q ω) (X.N q ω')
    Canonical.s X.phase q ω ω' = s ∧ Canonical.q X.phase q ω ω' = s - 1 ∧
    Canonical.sinSq X.phase q ω ω' = 1 - s ^ 2 ∧
    Canonical.U X.phase q ω ω' = X.N q ω - s • X.N q ω' ∧
    Canonical.V X.phase q ω ω' = X.N q ω' - s • X.N q ω ∧
    Canonical.sumN X.phase q ω ω' = X.N q ω + X.N q ω' ∧
    Canonical.Φ X.phase q ω ω' l l' = l * X.phase.phase ω q - l' * X.phase.phase ω' q :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace PairChoice

/-! ### Scales, caps and masses -/

section Scales

variable (o : PairChoice X)

/-- The frequency scale `Λ = 2^j`. -/
def Λ : ℝ := (2:ℝ) ^ o.j

/-- The distance `θ = |ν-ν'|` of the centres. -/
def gap : ℝ := ‖(o.ν 0 : Space) - o.ν 1‖

/-- The scaled distance `r = √Λθ` of the centres. -/
def scaledGap : ℝ := √o.Λ * o.gap

/-- The angular weight `η_σ` of the centre `σ`. -/
def weight (m : Fin 2) : Sphere → ℝ := (X.system o.j).η (o.ν m)

/-- The closed cap `B_σ` of the centre `σ`. -/
def B (m : Fin 2) : Set Sphere := (X.system o.j).B (o.ν m)

/-- The union of the two closed caps. It contains the centres. -/
def union : Set Sphere := o.B 0 ∪ o.B 1

/-- The mass `γ_σ` of the datum `h₀` with the weight `η_σ`. -/
def γ (m : Fin 2) : ℝ := (X.system o.j).γ o.h (o.ν m)

theorem mem_B {m : Fin 2} {ω : Sphere} : ω ∈ o.B m ↔ ‖(ω : Space) - o.ν m‖ ≤ C.caps.δ o.j :=
  (X.system o.j).mem_B

theorem Λ_ge : 1 ≤ o.Λ := one_le_pow₀ one_le_two

/-- The caps have the radius `δ = c_*/√Λ`, and the centres belong to them. -/
theorem radius (m : Fin 2) : C.caps.δ o.j = C.caps.c / √o.Λ ∧ 0 < C.caps.δ o.j ∧
    C.caps.δ o.j ≤ C.caps.c ∧ o.ν m ∈ o.B m := by
  have h₁ : C.caps.δ o.j = C.caps.c / √o.Λ := (C.caps.δ_eq o.j).1
  refine ⟨h₁,(C.caps.δ_mem o.j).1,?_,mem_closedBall_self (C.caps.δ_mem o.j).1.le⟩
  rw [h₁]
  exact div_le_self C.caps.c_mem.1.le (Real.one_le_sqrt.mpr o.Λ_ge)

theorem centre_union (m : Fin 2) : o.ν m ∈ o.union := by
  fin_cases m
  · exact .inl (o.radius 0).2.2.2
  · exact .inr (o.radius 1).2.2.2

/-- The centres belong to `Γ(Ω)`, are different and satisfy `r = √Λθ ≥ r_* ≥ 1`. The opposite order
has the same datum, distance and scaled distance, and the two caps, weights and masses are
exchanged. -/
theorem order_spec : (∀ m, o.ν m ∈ (X.system o.j).centres ((X.system o.j).Ω o.k)) ∧
    o.ν 0 ≠ o.ν 1 ∧ 0 < o.gap ∧ 1 ≤ C.caps.r ∧ C.caps.r ≤ o.scaledGap ∧
    o.swap.h = o.h ∧ o.swap.gap = o.gap ∧ o.swap.scaledGap = o.scaledGap ∧
    ∀ m, o.swap.ν m = o.ν m.rev ∧ o.swap.B m = o.B m.rev ∧ o.swap.weight m = o.weight m.rev ∧
      o.swap.γ m = o.γ m.rev := by
  have h₁ : o.swap.gap = o.gap := norm_sub_rev _ _
  exact ⟨fun m => (o.cap m).mem,o.separated.1,
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => o.separated.1 (Subtype.ext h)),C.caps.one_le_r,
    o.separated.2,rfl,h₁,congrArg (√o.Λ * ·) h₁,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩

/-- The mass is the norm `‖η_σ^{1/2}h₀‖` in `L²(dξ)`, the nonnegative square root of the integral of
`η_σ|h₀|²`. -/
theorem mass_spec (m : Fin 2) : 0 ≤ o.γ m ∧
    ENNReal.ofReal (o.γ m) = eLpNorm (angularMul (fun ω => √(o.weight m ω)) o.h) 2 volume ∧
    o.γ m = √(∫ ξ, o.weight m (unit ξ) * ‖o.h ξ‖ ^ 2) :=
  ⟨(X.system o.j).γ_nonneg _ _,(X.system o.j).γ_norm (o.cap m).centre o.datum,
    (X.system o.j).γ_eq (o.cap m).centre o.datum⟩

end Scales

/-! ### The ray caps of the two centres -/

section Caps

variable (o : PairChoice X) {K : ℝ} (hK : X.ComparedAt K) (hc : ∀ m, (o.cap m).Chord K)

/-- The cap data of a centre with the comparison constant `K`. -/
def centreCap (m : Fin 2) : Cap (X.transportAt hK) := (o.cap m).transportCap hK (hc m)

/-- Both caps have the datum `h₀` and the scale `Λ`, and each has its own centre, weight, closed cap
and mass, with `w_σ = √Λ(N_ω-N_σ)`. The radial data are `h_a = (λ/Λ)^a h₀`. -/
theorem centreCap_spec (m : Fin 2) : let b := o.centreCap hK hc m
    b.ν = o.ν m ∧ b.Λ = o.Λ ∧ b.c = C.caps.c ∧ b.δ = C.caps.δ o.j ∧ b.cap = o.B m ∧
    b.η = o.weight m ∧ b.h₀ = o.h ∧ b.γ = o.γ m ∧
    (∀ a ξ, b.h a ξ = (((‖ξ‖ / o.Λ) ^ a : ℝ) : ℂ) * o.h ξ) ∧
    ∀ q ω, b.w q ω = √o.Λ • (X.N q ω - X.N q (o.ν m)) :=
  ⟨rfl,rfl,rfl,(o.cap m).weighted_spec.2.1,(o.cap m).weighted_spec.1,rfl,rfl,
    (o.cap m).weighted_spec.2.2.1,fun _ _ => rfl,fun _ _ => rfl⟩

variable {ι : Type*} [Fintype ι] (e : SliceFrame X.datum.slab)

/-- The ray cap `A_σ^k[Y;h_a]` in the components of a frame of the slices. The slots `ι` of the
symbol come before the `k` increment slots. -/
def rayCap (m : Fin 2) (a : ℤ) (k : ℕ) (Y : Event → Sphere → EuclideanSpace ℂ ι) (q : Event) :
    PiLp 2 fun _ : ι => PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  blockSwap (Fin k → Fin 3) ι ℂ (((o.centreCap hK hc m).capData.operator e).signed a k Y q)

/-- The angular integral of the ray cap, and its length, which is the one with the increment slots
first. -/
theorem rayCap_angular (m : Fin 2) (a : ℤ) (k : ℕ) (Y : Event → Sphere → EuclideanSpace ℂ ι)
    (q : Event) : o.rayCap hK hc e m a k Y q = (∫ ω in o.B m, ((o.weight m ω : ℂ) *
        (o.centreCap hK hc m).F a ω (X.phase.phase ω q)) •
      (WithLp.toLp 2 fun i => WithLp.toLp 2 fun I : Fin k → Fin 3 => Y q ω i *
        ((∏ n, e.vector q (√o.Λ • (X.N q ω - X.N q (o.ν m))) (I n) : ℝ) : ℂ) :
          PiLp 2 fun _ : ι => PiLp 2 fun _ : Fin k → Fin 3 => ℂ) ∂σ) ∧
    ‖o.rayCap hK hc e m a k Y q‖ =
      ‖((o.centreCap hK hc m).capData.operator e).signed a k Y q‖ := by
  let T := blockSwap (Fin k → Fin 3) ι ℂ
  refine ⟨?_,T.norm_map _⟩
  have hB : (o.centreCap hK hc m).cap = o.B m := (o.centreCap_spec hK hc m).2.2.2.2.1
  refine (T.toContinuousLinearEquiv.integral_comp_comm _).symm.trans ?_
  change ∫ ω in (o.centreCap hK hc m).cap, _ ∂σ = _
  rw [hB]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  refine (map_smul T _ _).trans (congrArg _ ?_)
  ext i I
  exact mul_comm _ _

/-- The second slot of a pair for the symbol `Z`. The cap of `conj Z` on the second centre is formed
first and then conjugated. -/
def conjCap (a : ℤ) (k : ℕ) (Z : Event → Sphere → EuclideanSpace ℂ ι) (q : Event) :
    PiLp 2 fun _ : ι => PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun I =>
    conj (o.rayCap hK hc e 1 a k (fun q ω => conjArray (Z q ω)) q i I)

/-- For a real symbol, for instance the geometric fields and the cut amplitudes, the second slot is
the conjugate of the cap of the symbol itself. -/
theorem conjCap_real (a : ℤ) (k : ℕ) (Z : Event → Sphere → EuclideanSpace ℝ ι) (q : Event)
    (i : ι) (I : Fin k → Fin 3) :
    o.conjCap hK hc e a k (fun q ω => WithLp.toLp 2 fun i => (Z q ω i : ℂ)) q i I =
      conj (o.rayCap hK hc e 1 a k (fun q ω => WithLp.toLp 2 fun i => (Z q ω i : ℂ)) q i I) := by
  have h : (fun (q : Event) (ω : Sphere) => conjArray (WithLp.toLp 2 fun i => (Z q ω i : ℂ))) =
      fun q ω => WithLp.toLp 2 fun i => (Z q ω i : ℂ) := by
    funext q ω
    ext i
    exact Complex.conj_ofReal _
  change conj (o.rayCap hK hc e 1 a k _ q i I) = _
  rw [h]

/-- The length of the second slot is the length of the cap of `conj Z`. -/
theorem conjCap_norm (a : ℤ) (k : ℕ) (Z : Event → Sphere → EuclideanSpace ℂ ι) (q : Event) :
    ‖o.conjCap hK hc e a k Z q‖ = ‖((o.centreCap hK hc 1).capData.operator e).signed a k
      (fun q ω => conjArray (Z q ω)) q‖ := by
  refine Eq.trans ?_ (o.rayCap_angular hK hc e 1 a k _ q).2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => ?_
  exact congrArg (· ^ 2) (RCLike.norm_conj _)

end Caps

end PairChoice

/-! ### The weights of the ranks -/

namespace PrefixData.FullChoices

variable (C : FullChoices.{u} p)

/-- The weight `D_k = C_D(Ac_*)^k(1+k)^4` of the rank `k`, with the base `A` and the aperture `c_*`
of the parameters. -/
def rank (CD : ℝ) (k : ℕ) : ℝ := TransportCap.rank C.comparisons.A CD C.cap.caps.c k

theorem rank_eq (CD : ℝ) (k : ℕ) :
    C.rank CD k = CD * (C.comparisons.A * C.cap.caps.c) ^ k * (1 + k) ^ 4 := rfl

/-- For every finite list of prefactors there is a number `C_D ≥ 1`, chosen after the parameters and
hence independent of `j,p,k`, the centres and the datum, such that the weights `D_k` dominate every
bound `C₀(Bc_*)^k(1+k)^i` with a prefactor of the list, a base `0 ≤ B ≤ A` and `i ≤ 4`. -/
theorem exists_rank (L : Finset ℝ) : ∃ CD : ℝ, 1 ≤ CD ∧ (∀ C₀ ∈ L, C₀ ≤ CD) ∧
    ∀ C₀ ∈ L, ∀ B ∈ Icc 0 C.comparisons.A, ∀ i ≤ 4, ∀ k : ℕ,
      C₀ * (B * C.cap.caps.c) ^ k * (1 + k) ^ i ≤ C.rank CD k := by
  obtain ⟨M,hM⟩ := L.bddAbove
  have hc := C.cap.caps.c_mem.1.le
  refine ⟨max 1 M,le_max_left _ _,fun C₀ h => (hM h).trans (le_max_right _ _),
    fun C₀ h B hB i hi k => ?_⟩
  have h₁ : C₀ ≤ max 1 M := (hM h).trans (le_max_right _ _)
  have h₂ : 0 ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  have h₃ : (1:ℝ) ≤ 1 + k := le_add_of_nonneg_right k.cast_nonneg
  have h₄ : 0 ≤ B * C.cap.caps.c := mul_nonneg hB.1 hc
  calc C₀ * (B * C.cap.caps.c) ^ k * (1 + k) ^ i
      ≤ max 1 M * (B * C.cap.caps.c) ^ k * (1 + k) ^ i := by gcongr
    _ ≤ max 1 M * (C.comparisons.A * C.cap.caps.c) ^ k * (1 + k) ^ 4 := by
        have h₅ := hB.2
        have h₆ := mul_nonneg (hB.1.trans hB.2) hc
        gcongr

end PrefixData.FullChoices
end Curvature.Aggregation
