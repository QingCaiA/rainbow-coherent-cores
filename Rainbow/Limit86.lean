import Rainbow.Seven86
import Rainbow.Paint686
open Finset
namespace Rainbow.Long
open Nested Cuts
variable {V C : Type*} {Y Z : Finset V} {c : V → V → C}
  {j : C} {p q : V → C} {m k n r : ℕ}
lemma design6 (hk : 1 ≤ k) (pr : 1 ≤ r) (kr : k ≤ r^7) (rk : r^7 ≤ 128*k)
    (hn : 500*k*r ≤ n) (e : Money k) (he : (∑ i, e i) = edges n) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y Z j q p, Border c univ Y Z j q p := by
  let N := 4*k*r
  have vu : r^5 ≤ r^6 := Nat.pow_le_pow_right pr (by decide)
  have uk : r^6 ≤ 128*k := (Nat.pow_le_pow_right pr (show 6 ≤ 7 by decide)).trans rk
  have nk : k ≤ k*r := Nat.le_mul_of_pos_right _ pr
  let x := n-(r^6+6*N)
  have fit : r^6+7*N ≤ n := by unfold N;linarith
  have ex : n = r^6 + (x+N+N+N+N+N+N) := by unfold x; omega
  have nx : N ≤ x := by unfold x;omega
  have sv : r^4 ≤ r^5 := Nat.pow_le_pow_right pr (by decide)
  have cost : toll (r^5) (r^4) ≤ r^9 := by
    unfold toll
    linarith only [twice (r^4),congrArg (r^4*·) (Nat.sub_add_cancel sv),
      Nat.zero_le (r^4),Nat.zero_le (r^8)]
  have pay : k*toll (r^5) (r^4) < ∑ i, e i := by
    have p : 0 < k*r := by positivity
    have m1 : 2*k ≤ n := by linarith
    have big : 500*(k*r) ≤ n := by linarith only [hn]
    have sq := Nat.mul_le_mul big big
    have l : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    linarith only [he,twice n,l,sq,Nat.mul_le_mul_left k cost,
      Nat.mul_le_mul_left (k*r^2) rk,Nat.mul_pos p p]
  obtain ⟨j,hj⟩ := afford pay
  have fitj : toll (r^5) (r^4) ≤ e j := by omega
  have split : edges n = seed (r^6) (r^5) (r^4)+bill (r^6) (x+N+N+N+N+N+N)+toll (r^5) (r^4) := by
    have hv := cross (r^4) (r^5-r^4)
    rw [Nat.add_sub_of_le sv] at hv
    have hu := cross (r^5) (r^6-r^5)
    rw [Nat.add_sub_of_le vu] at hu
    rw [ex,cross,hu,hv,seed,bill,bill,toll]
    ring
  have pl := schedule6 hk pr kr (N:=N) le_rfl nx (spend e j (toll (r^5) (r^4))) (by have := spent fitj;omega)
  obtain ⟨c,Y,Z,p,q,sc,m,h,_⟩ := paint6 j sv pl (univ : Finset (Fin n)) (by simpa using ex)
  exact ⟨c,⟨sc,fun i => by rw [m,refund fitj]⟩,Y,Z,j,q,p,h⟩

end Rainbow.Long
