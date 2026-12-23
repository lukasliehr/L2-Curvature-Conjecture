import Curvature.Aggregation.CapInputs.SingleCap
import Curvature.TransportCap.Physical

/-!
# Caps with the increment slots after the symbol

For the last assertion of Lemma `st:fd139-1:test-transport`. The radial datum `v₁ = (Λ/λ)h₀` on the
annulus, zero elsewhere, at the exponent `0` gives the radial transforms of `h₀` at the exponent
`-1`. The real increment slots can be placed after the slots of the symbol. The cap obtained in this
way has at every point the length of the cap at the exponent `-1`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere σ)
open CapInputs (blockSwap)
open TransportCap (Cap Datum SliceFrame Transport)

/-- The radial datum `v₁(ξ) = (Λ/|ξ|)h₀(ξ)` for `|ξ|` in the annulus, zero elsewhere. -/
def annularShift (d : Datum) : Space → ℂ :=
  {ξ : Space | ‖ξ‖ ∈ d.annulus}.indicator fun ξ => ((d.Λ / ‖ξ‖ : ℝ) : ℂ) * d.h₀ ξ

/-- This is the datum `(λ/Λ)^{-1}h₀`. -/
theorem annularShift_eq (d : Datum) : annularShift d = d.h (-1) := by
  funext ξ
  by_cases hξ : ‖ξ‖ ∈ d.annulus
  · rw [annularShift,indicator_of_mem (show ξ ∈ {ξ : Space | ‖ξ‖ ∈ d.annulus} from hξ),Datum.h,
      zpow_neg_one,inv_div]
  · rw [annularShift,indicator_of_notMem (show ξ ∉ {ξ : Space | ‖ξ‖ ∈ d.annulus} from hξ),
      Datum.h_off hξ]

section Shift

variable {S K : ℝ} {G : Transport S K}

/-- The cap of the same angular weight and frequency with the radial datum `v₁`. -/
def shiftCap (c : Cap G) : Cap G where
  ν := c.ν
  Λ := c.Λ
  c := c.c
  one_le := c.one_le
  pos := c.pos
  le_one := c.le_one
  η := c.η
  borel_η := c.borel_η
  mem_η := c.mem_η
  off_cap := c.off_cap
  h₀ := annularShift c.toDatum
  borel_h := by
    rw [annularShift_eq]
    exact c.h_borel (-1)
  square := by
    rw [annularShift_eq]
    refine c.square.of_le_mul (c := 4) (c.h_borel (-1)).aestronglyMeasurable
      (.of_forall fun ξ => ?_)
    exact Datum.h_le (c := c.toDatum) (a := -1) ⟨by norm_num,by norm_num⟩ ξ
  annular := fun ξ hξ => by
    rw [annularShift_eq]
    exact Datum.h_off (c := c.toDatum) hξ
  j := c.j
  dyadic := c.dyadic
  chord := c.chord

/-- The radial transforms of `v₁` are the transforms of `h₀` at the exponent `-1`. -/
theorem shiftCap_F (c : Cap G) (θ : Sphere) (s : ℝ) : (shiftCap c).F 0 θ s = c.F (-1) θ s := by
  have h1 : (shiftCap c).h 0 = c.h (-1) := by
    funext ξ
    change ((((‖ξ‖ / c.Λ) ^ (0:ℤ) : ℝ)) : ℂ) * annularShift c.toDatum ξ = _
    rw [zpow_zero,Complex.ofReal_one,one_mul,annularShift_eq]
  have h2 : (shiftCap c).mass 0 θ = c.mass (-1) θ :=
    lintegral_congr fun r => by rw [h1]
  rw [Datum.F,Datum.F,h2,h1]
  rfl

variable {ι : Type*} [Fintype ι]

/-- The signed cap with the real increment slots after the slots of the symbol. -/
def lastSigned (c : Cap G) (e : SliceFrame G.slab) (a : ℤ) (k : ℕ)
    (T : ℝ × Space → Sphere → PiLp 2 fun _ : ι => ℂ) (q : ℝ × Space) :
    PiLp 2 fun _ : ι => PiLp 2 fun _ : Fin k → Fin 3 => ℂ :=
  ∫ θ in c.cap, ((c.η θ : ℂ) * c.F a θ (G.phase.phase θ q)) •
    (WithLp.toLp 2 fun i => WithLp.toLp 2 fun I : Fin k → Fin 3 =>
      T q θ i * ((∏ m, e.vector q (c.w q θ) (I m) : ℝ) : ℂ)) ∂σ

/-- The cap of `v₁` with the slots after the symbol is a unitary reindexing of the cap at the
exponent `-1`. -/
theorem lastSigned_shift (c : Cap G) (e : SliceFrame G.slab) (k : ℕ)
    (T : ℝ × Space → Sphere → PiLp 2 fun _ : ι => ℂ) (q : ℝ × Space) :
    lastSigned (shiftCap c) e 0 k T q =
      blockSwap (Fin k → Fin 3) ι ℂ ((c.capData.operator e).signed (-1) k T q) := by
  refine Eq.trans ?_ ((blockSwap (Fin k → Fin 3) ι ℂ).toContinuousLinearEquiv.integral_comp_comm _)
  refine integral_congr_ae (.of_forall fun θ => ?_)
  refine Eq.trans ?_ (map_smul (blockSwap (Fin k → Fin 3) ι ℂ) _ _).symm
  refine congrArg₂ (· • ·) (congrArg ((c.η θ : ℂ) * ·) (shiftCap_F c θ _)) ?_
  ext i I
  exact mul_comm _ _

theorem lastSigned_norm (c : Cap G) (e : SliceFrame G.slab) (k : ℕ)
    (T : ℝ × Space → Sphere → PiLp 2 fun _ : ι => ℂ) (q : ℝ × Space) :
    ‖lastSigned (shiftCap c) e 0 k T q‖ₑ = ‖(c.capData.operator e).signed (-1) k T q‖ₑ := by
  rw [lastSigned_shift]
  exact (blockSwap (Fin k → Fin 3) ι ℂ).enorm_map _

/-- The cap of a scalar symbol which is written as an array with one component has the length of the
scalar cap. -/
theorem signed_unique [Unique ι] (c : Cap G) (e : SliceFrame G.slab) (a : ℤ) (k : ℕ)
    (f : ℝ × Space → Sphere → ℝ) (q : ℝ × Space) :
    ‖(c.capData.operator e).signed a k
        (fun q θ => (WithLp.toLp 2 fun _ => (f q θ : ℂ) : PiLp 2 fun _ : ι => ℂ)) q‖ₑ =
      ‖c.signed e a k f q‖ₑ := by
  let J : ℂ →ₗᵢ[ℂ] PiLp 2 fun _ : ι => ℂ :=
    { toFun := fun z => WithLp.toLp 2 fun _ => z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun z => by
        rw [PiLp.norm_eq_of_L2]
        change √(∑ _ : ι, ‖z‖ ^ 2) = ‖z‖
        rw [Fintype.sum_unique,Real.sqrt_sq (norm_nonneg z)] }
  have h1 : (c.capData.operator e).signed a k
      (fun q θ => (WithLp.toLp 2 fun _ => (f q θ : ℂ) : PiLp 2 fun _ : ι => ℂ)) q =
        TransportCap.values (Fin k → Fin 3) J (c.signed e a k f q) := by
    refine Eq.trans ?_ ((TransportCap.values (Fin k → Fin 3) J).integral_comp_comm _)
    refine integral_congr_ae (.of_forall fun θ => ?_)
    refine Eq.trans ?_ (map_smul (TransportCap.values (Fin k → Fin 3) J) _ _).symm
    refine congrArg (((c.η θ : ℂ) * c.F a θ (G.phase.phase θ q)) • ·) ?_
    exact WithLp.ofLp_injective 2 (funext fun i => (map_smul J _ (f q θ : ℂ)).symm)
  rw [h1]
  exact (TransportCap.values (Fin k → Fin 3) J).enorm_map _

/-- For a scalar symbol, written as an array with one component, the length of the cap of `v₁` with
the slots after the symbol is the length of the scalar cap at the exponent `-1`. -/
theorem lastSigned_scalar [Unique ι] (c : Cap G) (e : SliceFrame G.slab) (k : ℕ)
    (f : ℝ × Space → Sphere → ℝ) (q : ℝ × Space) :
    ‖lastSigned (shiftCap c) e 0 k (fun q θ => WithLp.toLp 2 fun _ : ι => (f q θ : ℂ)) q‖ₑ =
      ‖c.signed e (-1) k f q‖ₑ :=
  (lastSigned_norm c e k _ q).trans (signed_unique c e (-1) k f q)

end Shift

end Curvature.Aggregation.CapTransfer
