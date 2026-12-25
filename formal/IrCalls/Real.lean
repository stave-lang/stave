import IrCalls.Sound
set_option autoImplicit false

namespace Ir.Calls

def listTypes : Types := ⟨#[.ref false 1, .slice 2 none, .int false .w8, .ref false 4, .slice 5 none, .ref false 6, .str, .ref true 5, .int false .size, .bool, .ref false 5,
    .ptr true 12, .adt 4970 [], .int false .w64, .int false .w32, .array 14 32, .array 8 23, .array 2 23, .ptr true 14, .ptr false 5, .ptr false 0,
    .vec 2 16, .mask 8 16, .int false .w16],
  #[none, none, none, none, none, none, none, none, none, none, none, none, some (.struct [8, 13, 14, 14, 14, 14, 15, 8, 8, 14, 14, 16, 17, 13]),
    none, none, none, none, none, none, none, none, none, none, none],
  #[⟨16, 8, []⟩, ⟨0, 0, []⟩, ⟨1, 1, []⟩, ⟨16, 8, []⟩, ⟨0, 0, []⟩, ⟨16, 8, []⟩, ⟨0, 0, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩,
    ⟨400, 8, [[0, 8, 16, 20, 24, 28, 32, 160, 168, 176, 180, 184, 368, 392]]⟩, ⟨8, 8, []⟩, ⟨4, 4, []⟩, ⟨128, 4, []⟩, ⟨184, 8, []⟩, ⟨23, 1, []⟩, ⟨8,
    8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨16, 16, []⟩, ⟨16, 16, []⟩, ⟨2, 2, []⟩]⟩

def listTables : Tables :=
  ⟨"x86_64-linux-v2", true, listTypes, [(4970, false, "runtime.state.State")], #[], #[], #[], none, none, none⟩

def headOf (id : Nat) (path : String) (params : List Ty) (ret : Option Ty) (known : Bool) (site : Nat) : Head :=
  ⟨⟨[id], false⟩, path, [], params, ret, [], none, none, false, known, false, false, some site, true⟩

def nameList : Array Block := #[
  ⟨[(0, 0), (1, 3)], #[⟨some 2, .sliceLen, some 8, [.val 1], [some 3], none⟩], .br ⟨1, [.int 0 (some 8)]⟩⟩,
  ⟨[(3, 8)], #[⟨some 4, .total .lt, some 9, [.val 3, .val 2], [some 8, some 8], none⟩], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[⟨some 5, .sliceLen, some 8, [.val 1], [some 3], none⟩,
    ⟨some 6, .addrElem, some 10, [.val 1, .val 3], [some 3, some 8], none⟩,
    ⟨some 7, .load, some 5, [.val 6], [some 10], none⟩,
    ⟨none, .call 1, none, [.int 91027 (some 14)], [some 14], none⟩,
    ⟨some 8, .call 3, some 0, [.val 7], [some 5], some 91027⟩,
    ⟨none, .call 1, none, [.int 91029 (some 14)], [some 14], none⟩,
    ⟨some 9, .call 4, some 9, [.val 8, .val 0], [some 0, some 0], some 91029⟩], .cbr (.val 9) ⟨4, []⟩ ⟨5, []⟩⟩,
  ⟨[], #[], .ret (some (.int 0 (some 9)))⟩,
  ⟨[], #[], .ret (some (.int 1 (some 9)))⟩,
  ⟨[], #[⟨some 10, .total .addWrap, some 8, [.val 3, .int 1 (some 8)], [some 8, some 8], none⟩], .br ⟨1, [.val 10]⟩⟩]

def setSite : Array Block := #[
  ⟨[(0, 14)], #[⟨some 1, .call 2, some 11, [], [], some 26783⟩,
    ⟨some 2, .addrField 2, some 18, [.val 1], [some 11], none⟩,
    ⟨none, .store, none, [.val 2, .val 0], [some 18, some 14], none⟩], .ret none⟩]

def stateBlock : Array Block := #[
  ⟨[], #[⟨some 0, .threadBlock, some 8, [], [], none⟩,
    ⟨some 1, .cast .exact, some 11, [.val 0], [some 8], none⟩], .ret (some (.val 1))⟩]

def strBytes : Array Block := #[
  ⟨[(0, 5)], #[⟨some 1, .slot, some 7, [], [], none⟩,
    ⟨none, .store, none, [.val 1, .val 0], [some 7, some 5], none⟩,
    ⟨some 2, .cast .exact, some 10, [.val 1], [some 7], none⟩,
    ⟨some 3, .cast .exact, some 19, [.val 2], [some 10], none⟩,
    ⟨some 4, .cast .exact, some 20, [.val 3], [some 19], none⟩,
    ⟨some 5, .load, some 0, [.val 4], [some 20], none⟩], .ret (some (.val 5))⟩]

def sliceEq : Array Block := #[
  ⟨[(0, 0), (1, 0)], #[⟨some 2, .call 5, some 9, [.val 0, .val 1], [some 0, some 0], some 118120⟩], .ret (some (.val 2))⟩]

def nameListOut : Array Block := #[
  ⟨[(0, 0), (1, 3)], #[⟨some 2, .slot, some 7, [], [], none⟩,
    ⟨some 3, .sliceLen, some 8, [.val 1], [some 3], none⟩], .br ⟨1, [.int 0 (some 8)]⟩⟩,
  ⟨[(4, 8)], #[⟨some 5, .total .lt, some 9, [.val 4, .val 3], [some 8, some 8], none⟩], .cbr (.val 5) ⟨2, []⟩ ⟨9, []⟩⟩,
  ⟨[], #[⟨some 6, .sliceLen, some 8, [.val 1], [some 3], none⟩,
    ⟨some 7, .addrElem, some 10, [.val 1, .val 4], [some 3, some 8], none⟩,
    ⟨some 8, .load, some 5, [.val 7], [some 10], none⟩,
    ⟨some 9, .threadBlock, some 8, [], [], none⟩,
    ⟨some 10, .cast .exact, some 11, [.val 9], [some 8], none⟩], .br ⟨3, [.val 10]⟩⟩,
  ⟨[(11, 11)], #[⟨some 12, .addrField 2, some 18, [.val 11], [some 11], none⟩,
    ⟨none, .store, none, [.val 12, .int 91027 (some 14)], [some 18, some 14], none⟩], .br ⟨4, []⟩⟩,
  ⟨[], #[⟨none, .store, none, [.val 2, .val 8], [some 7, some 5], none⟩,
    ⟨some 13, .cast .exact, some 10, [.val 2], [some 7], none⟩,
    ⟨some 14, .cast .exact, some 19, [.val 13], [some 10], none⟩,
    ⟨some 15, .cast .exact, some 20, [.val 14], [some 19], none⟩,
    ⟨some 16, .load, some 0, [.val 15], [some 20], none⟩], .br ⟨5, [.val 16]⟩⟩,
  ⟨[(17, 0)], #[⟨some 18, .threadBlock, some 8, [], [], none⟩,
    ⟨some 19, .cast .exact, some 11, [.val 18], [some 8], none⟩], .br ⟨6, [.val 19]⟩⟩,
  ⟨[(20, 11)], #[⟨some 21, .addrField 2, some 18, [.val 20], [some 11], none⟩,
    ⟨none, .store, none, [.val 21, .int 91029 (some 14)], [some 18, some 14], none⟩], .br ⟨7, []⟩⟩,
  ⟨[], #[⟨some 22, .call 5, some 9, [.val 17, .val 0], [some 0, some 0], some 118120⟩], .br ⟨8, [.val 22]⟩⟩,
  ⟨[(23, 9)], #[], .cbr (.val 23) ⟨10, []⟩ ⟨11, []⟩⟩,
  ⟨[], #[], .ret (some (.int 0 (some 9)))⟩,
  ⟨[], #[], .ret (some (.int 1 (some 9)))⟩,
  ⟨[], #[⟨some 24, .total .addWrap, some 8, [.val 4, .int 1 (some 8)], [some 8, some 8], none⟩], .br ⟨1, [.val 24]⟩⟩]

def listModule (level : Level) (body : Array Block) : Module := ⟨listTables, level, #[
  some ⟨headOf 4197 "ir.intrinsics.in_name_list" [0, 3] (some 9) false 91026, [], some body⟩,
  some ⟨headOf 1404 "runtime.panic.set_user_site" [14] none true 26782, [], some setSite⟩,
  some ⟨headOf 1450 "runtime.state.block" [] (some 11) false 27026, [], some stateBlock⟩,
  some ⟨headOf 5303 "std.mem.str_bytes" [5] (some 0) false 110115, [], some strBytes⟩,
  some ⟨headOf 7711 "std.slice.impl.eq" [0, 0] (some 9) false 118119, [], some sliceEq⟩,
  some ⟨headOf 7694 "std.slice.bytes_eq_any" [0, 0] (some 9) false 118014, [], none⟩]⟩

def listIn : Module := listModule .checked nameList
def listOut : Module := listModule .opt nameListOut

def listCert : Cert := ⟨[1, 2, 3, 4], [], #[
  (⟨#[.name 0, .name 1], [], [], ⟨0, 0, 0, [(0, .name 1), (1, .name 0)], [], .none⟩, [], ⟨0, 0, 0, [(0, .name 1), (1, .name 0)], [], .none⟩, [],
    [⟨16, 8, []⟩]⟩,
    .out <| .both <| .top <| .out <| .cut 1),
  (⟨#[.name 0, .name 1, .app .sliceLen none [] [.name 1], .name 3, .name 4], [2], [], ⟨0, 1, 0, [(0, .name 4), (1, .name 1), (2, .name 2), (3,
    .name 0)], [], .none⟩, [], ⟨0, 1, 0, [(0, .name 4), (1, .name 1), (2, .name 3), (3, .name 2), (4, .name 0)], [], .none⟩, [(0, .name 3)], [⟨16, 8,
    []⟩]⟩,
    .both <| .forkTop (.top <| .out <| .both <| .both <| .both <| .enter [] <| .enter [] <| .both <| .both <| .leave <| .out <| .both <| .both <|
      .leave <| .out <| .enter [0] <| .top <| .both <| .both <| .both <| .both <| .both <| .leave <| .out <| .enter [] <| .enter [] <| .both <|
      .both <| .leave <| .out <| .both <| .both <| .leave <| .out <| .enter [] <| .call 2) (.top <| .out <| .ret)),
  (⟨#[.name 0, .name 1, .name 2, .app .sliceLen none [] [.name 2], .name 4, .name 5], [3], [], ⟨4, 0, 1, [(2, .name 0)], [], .reg 9⟩, [⟨0, 2, 7, [(0,
    .name 5), (1, .name 2), (2, .name 3), (3, .name 1)], [], .none⟩], ⟨0, 7, 1, [(0, .name 5), (1, .name 2), (2, .name 4), (3, .name 3), (4,
    .name 1), (22, .name 0)], [], .none⟩, [(0, .name 4)], [⟨16, 8, []⟩]⟩,
    .leave <| .out <| .forkTop (.top <| .out <| .ret) (.top <| .out <| .both <| .top <| .out <| .cut 1))]⟩

theorem list_shown : verify kit listIn listOut 0 0 listCert = true := by decide +kernel

theorem list_pairs : Pairwise (kit.check fun _ _ _ => .ok listCert) listIn listOut := by
  refine ⟨rfl, rfl, fun f => ?_⟩
  match f with
  | 0 => exact .inr ⟨.inr rfl, by simp only [Kit.check, list_shown]; rfl⟩
  | f + 1 => exact .inl ⟨rfl, rfl⟩

theorem list_refines {W : World} (hA : Fine W listIn) (hB : Fine W listOut) : Refines W listIn listOut :=
  Kit.sound kit pairs _ hA hB list_pairs

end Ir.Calls
