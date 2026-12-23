import Curvature.Aggregation.AngularSlots.SingleSlots

/-!
# Products of two compact scalar caps

Definition `st:fd144-1:slots`. A slot has a lapse power in `[-3,3]`, a radial index in `{0,1,2}`, a
rank of the cap, one of the scalars `f`, `d_P f`, `Nf` and a list of coefficients from
`τ, χ, d, ζ, α`. The coefficients `k` and `𝔞` stand outside both caps. All arrays are taken in one
Borel orthonormal frame, in which a covector and the raised vector have the same entries. The
product array is `B₁ ⊗ conj B₂ ⊗ O`, its length is `|B₁| |B₂| |O|` and its norm is the one of
`L¹(dμ₄)`. A permutation of the tensor slots preserves the length.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Background (holder_nonnegative)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

variable {S Kg : ℝ}

/-! ### The choices -/

/-- The coefficients which are attached to a cap, `τ, χ, d, ζ, α`. -/
def attachedFields : Set CapField := {.tau,.chi,.d,.zeta,.alpha}

/-- The coefficients outside both caps, `k` and `𝔞 = ∇ log n`. -/
inductive OutsideField
  | k | acc

/-- The number of slots of an outside coefficient. -/
def OutsideField.rank : OutsideField → ℕ
  | k => 2
  | acc => 1

/-- The choices for one of the two caps. -/
structure CapSlot where
  /-- The lapse power. -/
  power : ℤ
  power_mem : power ∈ Icc (-3:ℤ) 3
  /-- The radial index. -/
  index : ℤ
  index_mem : index ∈ Icc (0:ℤ) 2
  /-- The rank of the cap. -/
  rank : ℕ
  /-- The scalar `f`, `d_P f` or `Nf`. -/
  scalar : ScalarSlot
  /-- The attached coefficients in their order. -/
  fields : List CapField
  fields_mem : ∀ C ∈ fields, C ∈ attachedFields

/-- The choices for both caps and the outside coefficients in their order. -/
structure SlotProduct where
  slot : Fin 2 → CapSlot
  outside : List OutsideField

/-- The rank of the tensor product of coefficients with an array of rank `r`. -/
def fieldRank (r : ℕ) : List CapField → ℕ
  | [] => r
  | C :: L => C.rank + fieldRank r L

/-- The rank of the tensor product of the outside coefficients. -/
def outsideRank : List OutsideField → ℕ
  | [] => 0
  | O :: L => O.rank + outsideRank L

/-- The rank of the symbol of a slot. -/
def CapSlot.symbolRank (s : CapSlot) : ℕ := fieldRank s.scalar.rank s.fields

/-! ### Arrays -/

/-- The array of a cap of rank `k` as one array, with the cap slots first. -/
def flatten {k a : ℕ} (z : PiLp 2 fun _ : Fin k → Fin 3 => Slots a) : Slots (k + a) :=
  WithLp.toLp 2 fun I => z (fun i => I (Fin.castAdd a i)) fun j => I (Fin.natAdd k j)

theorem flatten_norm {k a : ℕ} (z : PiLp 2 fun _ : Fin k → Fin 3 => Slots a) :
    ‖flatten z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.appendEquiv k a).symm _ _ fun I => rfl

/-- The complex conjugate of an array. -/
def conjArray {a : ℕ} (x : Slots a) : Slots a := WithLp.toLp 2 fun I => (starRingEnd ℂ) (x I)

theorem conjArray_norm {a : ℕ} (x : Slots a) : ‖conjArray x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => congrArg (· ^ 2) (RCLike.norm_conj _))

/-- A permutation of the tensor slots preserves the length. -/
theorem reorder_norm {a b : ℕ} (π : Fin a ≃ Fin b) (x : Slots a) : ‖slotPerm π x‖ = ‖x‖ :=
  (slotPerm π).norm_map x

namespace ChartedSlab

variable (G : ChartedSlab S Kg) (e : SliceFrame G.slab)

/-- In an orthonormal frame the entries of `ζ` and `d_P f` are the ones of the raised vectors, and
the entries of `d_P f` are `df(Π E_i)`. -/
theorem raised_entries (F : SymbolData G) {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere)
    (I : Fin 1 → Fin 3) :
    G.array e .zeta q θ I = (G.slab.slice q (Canonical.raise G.slab q (Canonical.zeta G.phase q θ))
      (e.basis q (I 0)) : ℂ) ∧
    F.scalarArray e .dP q θ I = (G.slab.slice q (Canonical.raise G.slab q
      (Canonical.screenD G.phase q θ fun q => F.f q θ)) (e.basis q (I 0)) : ℂ) ∧
    F.scalarArray e .dP q θ I = (NormalSlab.diff (E := Space) (Time.Domain.closedInterval G.pos)
      (fun q => F.f q θ) q (0,PhaseSlab.projN G.phase q θ (e.basis q (I 0))) : ℂ) :=
  ⟨congrArg (fun x : Slots 1 => x I) (covArray_raise e hq (Canonical.zeta G.phase q θ)),
    congrArg (fun x : Slots 1 => x I) (covArray_raise e hq
      (Canonical.screenD G.phase q θ fun q => F.f q θ)),rfl⟩

/-- The components of the outside coefficients. -/
def outsideArray : (O : OutsideField) → Event → Slots O.rank
  | .k, q => WithLp.toLp 2 fun I => ((two (G.slab.k q) fun i => e.basis q (I i) : ℝ) : ℂ)
  | .acc, q => G.lapseArray e q

/-- The metric length of an outside coefficient. -/
def outsideSize : OutsideField → Event → ℝ
  | .k, q => Canonical.len G.slab q (two (G.slab.k q))
  | .acc, q => G.lapseSlope q

theorem outsideArray_norm {q : Event} (hq : q.1 ∈ Icc 0 S) (O : OutsideField) :
    ‖G.outsideArray e O q‖ = G.outsideSize O q := by
  cases O with
  | k =>
    let θ : Sphere := ⟨EuclideanSpace.single 0 1,by simp⟩
    exact (G.array_norm hq e .k θ θ).1
  | acc => exact G.lapseArray_norm e hq

theorem outsideSize_nonneg (O : OutsideField) (q : Event) : 0 ≤ G.outsideSize O q := by
  cases O with
  | k => exact Canonical.len_nonneg _
  | acc => exact Real.sqrt_nonneg _

theorem outsideArray_borel (O : OutsideField) :
    Measurable ((Icc 0 S ×ˢ univ).restrict (G.outsideArray e O)) := by
  cases O with
  | k =>
    let θ : Sphere := ⟨EuclideanSpace.single 0 1,by simp⟩
    exact (G.array_borel e .k).at_angle θ
  | acc => exact G.lapseArray_borel e

/-- The ordered tensor product of the outside coefficients, or the scalar `1`. -/
def outsideProduct (q : Event) : (L : List OutsideField) → Slots (outsideRank L)
  | [] => WithLp.toLp 2 fun _ => 1
  | O :: L => tensorProd (G.outsideArray e O q) (outsideProduct q L)

/-- The ordered tensor product of the listed coefficients and an array. -/
def attach (q : Event) (θ : Sphere) {r : ℕ} (x : Slots r) :
    (L : List CapField) → Slots (fieldRank r L)
  | [] => x
  | C :: L => tensorProd (G.array e C q θ) (attach q θ x L)

theorem outsideProduct_norm {q : Event} (hq : q.1 ∈ Icc 0 S) (L : List OutsideField) :
    ‖G.outsideProduct e q L‖ = (L.map (G.outsideSize · q)).prod := by
  induction L with
  | nil =>
    rw [outsideProduct,EuclideanSpace.norm_eq]
    simp [outsideRank]
  | cons O L h =>
    refine (tensorProd_norm (G.outsideArray e O q) (G.outsideProduct e q L)).trans ?_
    rw [h,G.outsideArray_norm e hq,List.map_cons,List.prod_cons]

theorem attach_norm {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) {r : ℕ} (x : Slots r)
    (L : List CapField) :
    ‖G.attach e q θ x L‖ = (L.map (G.size · q θ)).prod * ‖x‖ := by
  induction L with
  | nil => exact (one_mul ‖x‖).symm
  | cons C L h =>
    refine (tensorProd_norm (G.array e C q θ) (G.attach e q θ x L)).trans ?_
    rw [h,(G.array_norm hq e C θ θ).1,List.map_cons,List.prod_cons,mul_assoc]

theorem outsideProduct_borel (L : List OutsideField) :
    Measurable ((Icc 0 S ×ˢ univ).restrict fun q => G.outsideProduct e q L) := by
  induction L with
  | nil => exact measurable_const
  | cons O L h =>
    exact tensorProd_continuous.measurable.comp ((G.outsideArray_borel e O).prodMk h)

theorem attach_borel {r : ℕ} {x : Event → Sphere → Slots r} (hx : JointBorel S x)
    (L : List CapField) : JointBorel S fun q θ => G.attach e q θ (x q θ) L := by
  induction L with
  | nil => exact hx
  | cons C L h =>
    exact (G.array_borel e C).comp₂ h (Φ := tensorProd) tensorProd_continuous.measurable

theorem attach_smul (q : Event) (θ : Sphere) {r : ℕ} (c : ℂ) (x : Slots r) (L : List CapField) :
    G.attach e q θ (c • x) L = c • G.attach e q θ x L := by
  induction L with
  | nil => rfl
  | cons C L h =>
    exact (congrArg (tensorProd (G.array e C q θ)) h).trans (tensorProd_smul _ _ _)

end ChartedSlab

/-! ### The symbol of a slot and the product -/

namespace CapSlot

variable {G : ChartedSlab S Kg} (F : SymbolData G) (e : SliceFrame G.slab) (s : CapSlot)

/-- The symbol of a slot, `b^r` times the tensor product of the coefficients and the scalar. -/
def symbol (q : Event) (θ : Sphere) : Slots s.symbolRank :=
  G.lapseFactor s.power q θ • G.attach e q θ (F.scalarArray e s.scalar q θ) s.fields

theorem symbol_norm {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    ‖s.symbol F e q θ‖ = G.phase.b q θ ^ s.power * ((s.fields.map (G.size · q θ)).prod *
      F.scalarSize s.scalar q θ) := by
  have h := G.lapse_power hq θ s.power_mem
  refine (norm_smul (G.lapseFactor s.power q θ)
    (G.attach e q θ (F.scalarArray e s.scalar q θ) s.fields)).trans ?_
  rw [G.attach_norm e hq,F.scalarArray_norm hq,ChartedSlab.lapseFactor,Complex.norm_real,
    Real.norm_of_nonneg h.1.le]

/-- The symbols vanish off the closed label interval of the scalar. -/
theorem symbol_off {q : Event} (hq : q.1 ∈ Icc 0 S) {θ : Sphere}
    (hθ : G.phase.phase θ q ∉ Icc F.lo F.hi) : s.symbol F e q θ = 0 := by
  refine norm_eq_zero.mp ?_
  rw [s.symbol_norm F e hq,← F.scalarArray_norm hq e,F.scalarArray_off hq e _ hθ,norm_zero,mul_zero,
    mul_zero]

theorem symbol_borel : JointBorel S (s.symbol F e) :=
  (G.lapseFactor_borel s.power).comp₂ (G.attach_borel e (F.scalarArray_borel e s.scalar) s.fields)
    (Φ := fun c x => c • x) (continuous_fst.smul continuous_snd).measurable

end CapSlot

namespace ScalarPair

variable {κ : PairConstants} {G : ChartedSlab S Kg} (P : ScalarPair κ G) (e : SliceFrame G.slab)

/-- The cap of a slot with its own radial index and rank. -/
def slotCap (m : Fin 2) (s : CapSlot) :
    Event → PiLp 2 fun _ : Fin s.rank → Fin 3 => Slots s.symbolRank :=
  P.A m e s.index s.rank (s.symbol P.symbol e)

variable (T : SlotProduct)

/-- The product array `B₁ ⊗ conj B₂ ⊗ O`. -/
def product (q : Event) : Slots ((((T.slot 0).rank + (T.slot 0).symbolRank) +
    ((T.slot 1).rank + (T.slot 1).symbolRank)) + outsideRank T.outside) :=
  tensorProd (tensorProd (flatten (P.slotCap e 0 (T.slot 0) q))
    (conjArray (flatten (P.slotCap e 1 (T.slot 1) q)))) (G.outsideProduct e q T.outside)

/-- The length of the product array is the product of the lengths. -/
theorem product_length (q : Event) : ‖P.product e T q‖ = ‖P.slotCap e 0 (T.slot 0) q‖ *
    ‖P.slotCap e 1 (T.slot 1) q‖ * ‖G.outsideProduct e q T.outside‖ := by
  rw [product,tensorProd_norm,tensorProd_norm,conjArray_norm,flatten_norm,flatten_norm]

/-- The norm of a product, the integral of its length over the slab. -/
def productNorm : ℝ≥0∞ := eLpNorm (P.product e T) 1 G.dV

theorem productNorm_eq : P.productNorm e T = ∫⁻ q, ‖P.slotCap e 0 (T.slot 0) q‖ₑ *
    ‖P.slotCap e 1 (T.slot 1) q‖ₑ * ‖G.outsideProduct e q T.outside‖ₑ ∂G.dV := by
  rw [productNorm,eLpNorm_one_eq_lintegral_enorm]
  refine lintegral_congr fun q => ?_
  rw [← ofReal_norm,P.product_length,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm,ofReal_norm]

theorem slotCap_borel (m : Fin 2) (s : CapSlot) :
    Measurable ((Icc 0 S ×ˢ univ).restrict (P.slotCap e m s)) :=
  ((P.cap m).cap_borel e (-s.index) s.rank ((s.symbol_borel P.symbol e).on_cap P m)).1

theorem slotCap_strongly (m : Fin 2) (s : CapSlot) :
    AEStronglyMeasurable (P.slotCap e m s) G.dV :=
  slab_strongly G.dV_mem (P.slotCap_borel e m s)

theorem slotCap_measurable (m : Fin 2) (s : CapSlot) :
    AEMeasurable (fun q => ‖P.slotCap e m s q‖ₑ) G.dV := (P.slotCap_strongly e m s).enorm

theorem outside_measurable (L : List OutsideField) :
    AEMeasurable (fun q => ‖G.outsideProduct e q L‖ₑ) G.dV :=
  (slab_strongly G.dV_mem (G.outsideProduct_borel e L)).enorm

end ScalarPair

end Curvature.Aggregation.CapInputs
